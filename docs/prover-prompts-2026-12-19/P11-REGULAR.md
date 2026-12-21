# Regular variables along a word in wild type

Use the preprojective Perron order $g$ for a connected wild mutation-acyclic quiver. Write $T$ and $R$ for its transjective and regular labels. We consider an input in the prescribed cyclic class with heights $p$ given by $d_{ij}=g_{ij}+p_j-p_i$ on arrows, with $p_r\in\{0,1\}$ on $R$ and $p_t=1$ on $T$. Together with the section test this covers every remaining candidate. [Transjective comparisons](P11-TRANSJECTIVE.md)

## The graph

Fix any word. A variable occurrence lasts from the step at which the variable enters the cluster until the step at which it leaves. Initial variables start at time zero. Even if a variable reappears, give its new occurrence a fresh vertex. Use only occurrences of regular variables. In each cluster use the local preprojective order, again denoted $g$.

* For each edge joining two regular labels in the cluster, add an arc between their current occurrences in order of precedence in $g$.
* In the last cluster only, for every directed two-path $i\to k\to j$ of reference degree sum one with regular endpoints, add the arc from $j$ to $i$. The middle label may be of either type.

An arc from $u$ to $v$ imposes $p_u\le p_v$. Retain all arcs, including those from clusters visited earlier in the word.

**Proposition.** The word admits a proper lift ending linearly proper if and only if the graph has no path from an initial regular occurrence of height one to an initial regular occurrence of height zero. In case of success there is such a lift with every transjective height one throughout, and all regular heights binary. In the first rule one can equivalently use an arc $x\to y$ whenever $\operatorname{Hom}(Y,X)\ne0$ between distinct current regular modules.

## Proof

Over this finite walk take two roots sufficiently far apart that each cluster has both distinguished orders given by c-sign propagation from the respective roots. The first gives $g$, the second gives $g+\Delta t$, where $t$ is the indicator of the current transjective labels and $\Delta t(i\to j)=t_j-t_i$. This follows from the section formula simultaneously for the finite set of variable occurrences in the walk. A sign bit is zero for plus and one for minus. For a step at $k$ with reference bit $s_g$ and actual bit $s$, keep all untouched heights and set

$$p'_k=p_k+s-s_g.$$

This maintains the degree formula by the reversed incidence and shortcut rules. In particular, if the type changes, the corresponding bit for the second root is $s_g+t'_k-t_k$. Its heights and $t'$ agree because they agree on the untouched labels and give the same degree differences on a connected graph. Thus the first root uses plus at a change from regular to transjective, and minus at a change from transjective to regular.

In any lift, the bounds zero and one on edge degrees imply each precedence inequality. The final two-path inequalities follow by linear properness. The heights of a surviving variable are constant, so all directed paths impose their indicated comparisons on the initial heights.

Conversely assign height one to the regular occurrences reachable from high initial occurrences, including those initial occurrences themselves. Give every other regular occurrence height zero. Give transjective occurrences height one. This agrees with the input by the path test. For every edge its precedence comparison holds. Indeed a mixed edge places the regular variable first since both $g$ and $g+\Delta t$ have degrees in $\{0,1\}$. Together with binarity the comparisons guarantee the edge bounds. At the last cluster a two-path of reference sum zero has actual sum at most one. A two-path of reference sum one imposes $p_j\le p_i$, which holds by construction for regular endpoints. If $i$ is transjective it holds by $p_i=1$. The case of $i$ regular and $j$ transjective is excluded by the linear properness of $g+\Delta t$.

It remains to prove that the prescribed heights give an available sign at every step. We must have $s=s_g+p'_k-p_k\in\{0,1\}$. This holds for two transjective occurrences and for changes of type by the bit calculation above. Consider a regular-to-regular exchange. If $s_g=0$, there is at least one outgoing neighbor $j$ of $k$. Otherwise the signed update would just negate column $k$ of $C$, hence negate column $k$ of its Euler dual $D$. The old and new columns of $D$ are both negative since the summands are modules in the common early section. The arrow $k\to j$ has reference degree zero before the move, and $j\to k'$ has reference degree zero afterwards. Thus $p_k\le p_j\le p'_{k}$, giving the required bit. In fact $j$ is regular since it precedes the new regular occurrence on a common edge. When $s_g=1$ the reverse move is plus and gives $p'_k\le p_k$. These comparisons explain why the graph needs only the edges at the individual times.

A bit zero requires all old outgoing arrows at $k$ forward and a bit one requires all incoming arrows forward. These conditions follow from the nonnegativity of the prescribed reversed degrees $s-d_{kj}$ and $1-s-d_{ik}$. The legal step produces exactly the prescribed degrees on the new cluster. Induction gives the lift. [Degree rules](P11-TLP-GENERAL.md#31-the-cyclic-class-and-linear-properness-proved)

Finally the strict upper triangular supports of $U-I$ and $U^{-1}-I$ have the same transitive closure by finite geometric inversion in each direction. On an ordered edge between different types the regular variable comes first. Thus all vertices on a precedence path between regular endpoints are regular. The same transitive-closure identity holds within the regular block, where $(U^{-1})_{xy}=\dim\operatorname{Hom}(Y,X)$ by the tilting formula. This proves the assertion about the first rule. $\square$

## Eliminating occurrences as they end

Add two fixed vertices $a,b$ representing heights $1,0$, with arcs from $a$ to the initial high regular occurrences and from the initial low regular occurrences to $b$. The obstruction is a directed path from $a$ to $b$.

At every step add the comparisons of the current cluster. Just before changing label $k$, insert $u\to v$ for each pair of arcs $u\to k$ and $k\to v$, with $u,v\ne k$, then erase all arcs incident to $k$. Reuse slot $k$ for the incoming occurrence. In the last cluster add the endpoint comparisons as well and eliminate the remaining occurrences. Accept precisely when the arc $a\to b$ is absent.

Indeed, eliminating $k$ preserves reachability on the surviving vertices. A simple path through $k$ uses it once and can use the inserted arc. Conversely each inserted arc expands to a walk through $k$. Every future arc of the full occurrence graph has both ends among the surviving or future occurrences, so the same argument applies with any fixed continuation. This proves the update by induction and explains the fresh slot even for an immediate repetition of a letter.

The stored graph takes at most $(n+2)^2$ bits. Given the cluster data, one elimination and insertion of current comparisons take $O(n^2)$ Boolean operations, and the endpoint takes $O(n^3)$. One can test several endpoints on the same prefix by doing the terminal operations on a copy. The space bound here concerns the graph. The exchange entries needed to compute new clusters can grow along the word.

The function `word_test(B, order, word)` uses this elimination for the binary inputs above. On other orders in the prescribed cyclic class it uses the difference-table update. For orders outside that class it checks each sign by adding the required out-neighbor versus in-neighbor precedences, taking a linear extension when possible, and keeping all successor wiggle classes. Components admit independent lifts since moves in different components commute. [Implementation](checks/p11_regular.py) · [Comparison with direct lifts](checks/p11_regular_compare.py)

## A quadratic lower bound for summaries of specified prefixes

Consider an exact summary of a mutation prefix that, given a suffix, determines whether the concatenated word has any proper lift from a fixed initial class ending LP. Allow the query procedure to know the initial instance, current labelled matrix and length of the prefix for free. The next example requires $\Omega(n^2)$ bits of additional information in the worst case. This concerns the specified-word problem. The initial matrices below are acyclic, so the all-words TLP question on them has the linear-time recognition test.

**Theorem.** For each $k\ge1$ one instance on $8k+2$ labels has $2^{k^2}$ prefixes of the same length reaching the same labelled matrix, pairwise distinguishable by suffixes of length eight. Each prefix has a lift ending LP. Every arrow of the starting matrix has weight one.

**Construction.** For $1\le i,j\le k$ use the chains

$$a_i\to b_i\to c_i\to d_i,\qquad e_j\to f_j\to g_j\to h_j.$$

Include every $d_i\to e_j$ and all $a_i\to H$ and $Z\to h_j$. Start in the order $H$, then all left chains, then all right chains, then $Z$, with each chain in its displayed order. Exactly $a_i\to H$ and $Z\to h_j$ are cut. Throughout use the [degree and sign rules](P11-TLP-GENERAL.md#31-the-cyclic-class-and-linear-properness-proved), which apply because the initial matrix is acyclic and the initial degrees are potential differences. Take potential one on $H$, minus one on $Z$ and zero on the chains.

Request all $c_i$ and all $f_j$ once. They are pairwise nonadjacent with all incident degrees zero, so their sign bits $x_i,y_j$ can be chosen independently. Denote the new matrix by $M$. In place of the two middle incidences of the two chains we now have the following triangles, with degrees in parentheses.

$$b_i\xrightarrow{(0)}d_i\xrightarrow{(x_i)}c_i\xrightarrow{(1-x_i)} b_i,
\qquad e_j\xrightarrow{(0)}g_j\xrightarrow{(y_j)} f_j\xrightarrow{(1-y_j)}e_j.$$

The other incidences and degrees persist. Every one of these $2^{2k}$ distinct classes is LP since the cut edges have disjoint tails and heads as sets.

**Imposing one comparison.** At $M$ request $d_i,e_j,e_j,d_i$. The two initial requests can be made exactly when $x_i\le y_j$. In fact the first bit $s$ must be at least $x_i$, and either such bit is legal since $b_i\to d_i$ has degree zero. At $e_j$ the arrow $e_j\to d_i$ now has degree $s$ and the incoming arrow $f_j\to e_j$ has degree $1-y_j$. All other incidences at $e_j$ have degree zero, including the new $b_i\to e_j$. Thus the second request requires $s=0$ or $y_j=1$. Whenever the two steps are possible they can be retraced with opposite signs.

Every lift that finishes the block returns to the same class it started from. Compare with a retracing lift. Their degree difference at the return to $M$ is $\Delta p$, with $p$ zero off $d_i,e_j$, since only a requested coordinate can change in the relative height update. The three degrees on $b_i\to d_i\to e_j\to g_j$ were zero, so

$$0=p_{b_i}\le p_{d_i}\le p_{e_j}\le p_{g_j}=0.$$

The same argument applies to the padding word $d_i,d_i,d_i,d_i$, which always has a retracing lift.

For a subset $S\subseteq [k]\times[k]$, take the setup followed by the $k^2$ blocks in lexicographic order, using the comparison block on $S$ and padding elsewhere. The length is $2k+4k^2$. The reachable classes at $M$ are exactly the assignments satisfying $x_i\le y_j$ for all $(i,j)\in S$. They include the all-zero assignment.

**Reading a comparison.** To query $(i,j)$, append

$$a_i,b_i,b_i,a_i,\quad g_j,h_j,h_j,g_j.$$

The first request is forced minus by $a_i\to H$. It gives $b_i\to a_i$ degree one, so the second request needs $c_i\to b_i$ forward, i.e. $x_i=1$. This suffices since every other incoming degree there is zero. The first four requests only affect the left part, leaving the incidences and degrees at $g_j,h_j$ fixed. At $g_j$ a minus step would give $h_j\to g_j$ degree one while $Z\to h_j$ stays cut. The request at $h_j$ therefore requires a preceding plus, possible exactly when $y_j=0$. That plus makes the only outgoing arrow at $h_j$ forward. Both halves can be retraced whenever these tests pass, giving an LP endpoint.

Consequently the suffix succeeds precisely when $(i,j)\notin S$. For a missing pair take just $x_i=1$ among the left bits and just $y_j=0$ among the right bits. Two different subsets have a distinguishing query. Their summaries must be distinct, giving the $k^2$-bit lower bound. Isolated labels may be added to reach intermediate orders. $\square$

[Exact check at $k=1,2$](checks/p11_prefix.py)

## Directed reachability in the mixed regular case

**Theorem.** Let $G$ be a DAG on $m\ge1$ vertices in topological order. There is a connected wild mutation-acyclic input on $3m+7$ labels, with binary heights taking both values on regular labels and value one on the transjective labels, with the following properties.

* For each $S\subseteq E(G)$ a prefix of length $m+4|E(G)|$ reaches the same labelled matrix. Its possible endpoint classes are in bijection with the binary vectors satisfying $x_i\le x_j$ for all $ij\in S$. Each such class is LP.
* Given $i,j$, an eight-letter suffix stalls from every lift if $j$ is reachable from $i$ in $(V(G),S)$, including reachability in zero steps. Otherwise some lift ends LP.

In particular a complete bipartite DAG with both parts of size $k$ gives $2^{k^2}$ distinguishable summaries already on $6k+7$ labels. This proves the quadratic bound within the mixed regular case of the specified-word problem.

### The acyclic root and the reference

Use an inside set $I$ consisting of $a,h,H,Z,K$ and triples $b_i,c_i,d_i$ for $1\le i\le m$. Use two outside vertices $r,s$. Take the acyclic root $Q$ with the following unit arrows, together with $r\to s$ of weight three.

$$
 r\to a,\qquad a\to H\to s,\qquad
 a\to b_i\to c_i\to d_i\to h,\qquad
 d_i\to b_j\quad(ij\in E(G)),\qquad h\to Z\to K\to s.
$$

The weight-three edge gives wild type. Our input $B$ is obtained by sweeping $I$ once in the topological order $a,(b_i,c_i,d_i)_{i=1}^m,h,H,Z,K$, then mutating $Z$ once more. Write $t_i$ for the number of paths from $r$ to $b_i$ and $t=\sum_i t_i$. Thus $t_i=1+\sum_{j\to i} t_j$. Within $I$ the sweep restores the arrows, and the extra mutation replaces $h\to Z\to K$ by $h\to K\to Z\to h$. The outside arrows are

$$
 r\to a\ (t),\quad r\to d_i\ \left(t-t_i+\sum_{i\to j}t_j\right),\quad H\to r\ (1),\quad K\to r\ (t),\quad
 s\to H,\quad s\to K,\quad r\to s\ (4+t),
$$

omitting weights zero. To check this, each swept vertex is a source inside $I$ at its turn. Its incoming weight from $r$ then counts the paths to it by the path recursion. Its final row entry **from** $r$ is minus that count plus the sum of the counts at its original inside successors. The original sinks $H,K$ in $I$ contribute their counts to $r\to s$ and reverse their incidences with $s$. Vertex $Z$ has zero outside incidence at the extra mutation. The displayed weights have $O(m)$ bits.

All of $I$ is regular at $B$, and $r,s$ are transjective. Let $E$ be the Euler matrix of $Q$ and $E_I$ its inside restriction. During the sweep the c-column being fired is the corresponding column of $E_I^{-1}$ extended by zero, by the path recursion. It is positive. The signed updates on $I$ give the final block $-E_I^{-1}E_I^T$ by negating each column and adding the later contributions from its original successors. No step adds to column $r$, and steps $H,K$ add to column $s$. Thus with $f=e_H+e_K$ the c-matrix after the sweep in block order $I,r,s$ is

$$C=\begin{pmatrix}-E_I^{-1}E_I^T&0&E_I^{-1}f\\0&1&0\\0&0&1\end{pmatrix}.$$

The top block row of $EC$ is $(-E_I^T,0,0)$, so the inside columns of $D=(EC)^{-T}$ are $-E_I^{-1}$ extended by zero. Hence the inside summands are the injectives of the inside quiver, extended by zero. At the extra mutation the column at $Z$ is $e_K$ since $K$ has only predecessor $Z$ in $I$. The only outgoing neighbor of $Z$ is $K$. Thus the new summand class is the difference of the injective columns at $K$ and $Z$, namely $e_K$. The outside variables are the original shifted projectives. [Dual formula](P11-HEIGHTS.md#the-seed-used-as-reference)

To verify regularity for all these modules, put $y=-E^{-1}E^Tx$. The cone $x\ge0,\ x_r\ge x_s$ is forward invariant. Indeed $y_s=3x_r+x_H+x_K-x_s\ge 2x_r+x_H+x_K$. At each $v\in I$, work backwards in the topological order. Some successor has new coordinate at least $x_v$, so $y_v\ge\sum_{u\to v}x_u$ by $Ey=-E^Tx$. This starts at the sinks of $I$ by the formula for $y_s$. Finally $y_r\ge3y_s-x_r\ge y_s$. The inverse calculation uses the reversed quiver, which still has a source and sink joined by three arrows, with every inside vertex on a path between them. Both starting cones contain every nonnegative vector supported on $I$. All its translates stay nonnegative in both directions, excluding preprojective and preinjective modules.

The reference $g$ lists $I$ before $r,s$, in the above topological order on $I$ with $K,Z$ interchanged. Indeed a mixed edge places the regular variable first. The outside projectives give the comparison $r$ before $s$ by the nonzero maps $P_s\to P_r$. On $I$, the section order from $Q$ and the preprojective reference agree by the section formula. The inside Gram matrix after the sweep is $E_I$, by the Coxeter isometry. The extra plus at $Z$ cuts just $Z\to h$ there. [Sections](P11-TRANSJECTIVE.md#sections-and-the-two-reference-orders)

Take the order

$$ H,r,s,a,(b_i,c_i,d_i)_{i=1}^m,h,K,Z.$$

Relative to $g$ it has height one exactly at $H,r,s$. Its cuts are $a\to H, Z\to h, K\to r,s\to H$. These have no consecutive pair.

### Blocks and queries

Mutate all $c_i$ in increasing order, independently with bits $x_i$. Denote the resulting matrix by $M$. At each triple the changed arrows and degrees are

$$ b_i\xrightarrow{(0)}d_i\xrightarrow{(x_i)}c_i\xrightarrow{(1-x_i)} b_i.$$

All assignments occur and give LP classes. For each $ij\in E(G)$ in any fixed enumeration, use $d_i,b_j,b_j,d_i$ if $ij\in S$, otherwise four copies of $d_i$. The first bit $v$ of a selected block must satisfy $v\ge x_i$, since $d_i\to c_i$ has degree $x_i$ and the other incident arrows are forward. At $b_j$ the outgoing arrow to $d_i$ has degree $v$ and the incoming one from $c_j$ degree $1-x_j$. All other incidences there are forward, including any new arrows from $b_i$ and $r$. Thus $v\le x_j$ is necessary and sufficient at this step. Retrace the two moves. Every possible return again gives exactly the original class by the uncut path $b_i\to d_i\to b_j\to d_j$ and the same height argument as before. It applies to padding as well. This proves the first assertion.

Append $a,b_i,b_i,a,d_j,h,h,d_j$. The cut $a\to H$ forces minus, making $b_i\to a$ cut, so the second step requires $x_i=1$. This suffices since the other incoming arrows at $b_i$ are forward. After the first four moves the degrees at $d_j\to c_j,d_j\to h,Z\to h$ are unchanged, as their endpoints were untouched. A minus at $d_j$ would leave consecutive cuts $Z\to h\to d_j$. Thus the next two steps require $x_j=0$. With that value a retracing first half followed by plus at $d_j$ allows plus at $h$, as each outgoing arrow there is forward. Retracing again gives an LP endpoint. There is an assignment with $x_i=1,x_j=0$ precisely when $j$ is unreachable from $i$, by taking the indicator of the set reachable from $i$. $\square$

### Arbitrarily many changes of time direction

Use the chain $1\to2\to\cdots\to m$, select every edge, and query $(1,m)$, for $m\ge 2$. Use only the incidence arcs of the occurrence graph, which suffice for a stall. Tag each arc of a witnessing path by any time when its comparison is present. Every path from an initial high to an initial low regular occurrence must contain, in order, the times immediately after the second letters of the blocks for

$$ (1,2),(2,3),\ldots,(m-1,m).$$

This holds for any permutation of the blocks. Alternating early and late positions therefore forces arbitrarily many changes between increasing and decreasing time along the path.

**Proof.** For each $q=1,\ldots,m-1$ take the setup bits $x_i=[i\le q]$. Within block $ij$ take bits $x_i,x_j,1-x_j,1-x_i$. Use the same retracing query bits $1,1,0,0,0,0,1,1$ for every $q$. Use the height update $p'_k=p_k+s-s_g$ even at an illegal step. Outside block $(q,q+1)$ all the specified signs are legal. Within that block the first sign is legal. Only at the time immediately after the second letter can the heights violate an incidence comparison. Indeed each opposite-bit reversal restores the earlier heights, since the reference bit of the inverse step is opposite (the same seed returns on backtracking). Thus the third letter already recovers the state after the first. This calculation uses formal heights at the exceptional time and requires no legal move out of that state.

For any occurrence, its assigned height is weakly increasing as a function of $q$. At each setup or first use of a label in a block one adds a weakly increasing bit minus a fixed reference bit. Opposite-bit reversals restore the old value. The query bits are constant. Give the occurrence the least index $q$ at which its height is at least one, using $m$ if it never is. On an arc whose index increases from $u$ to $v$, the height inequality fails for every $u\le q<v$. Hence $v=u+1$ and this arc can be present only at the specified time of block $(u,u+1)$. Initial high and low occurrences have indices $1$ and $m$. The path must make every indicated increase in order. $\square$

[Instance checks](checks/p11_dag.py)

## Keeping one regular variable fixed

Fix distinct regular variables $X,Y$ in a cluster. Consider the comparison $p_X\le p_Y$ by itself, with the initial heights at the other labels free. We first ask when some word avoiding $X$ admits no proper lift from **any** initial class with $p_X>p_Y$. At the final cluster of this question the only requirement is that the last requested move was legal. Call such a word a **stall witness**. The distinction from an LP endpoint matters when the last matrix has a blocked direction which the word has yet to request.

Form the directed graph $G_X$ on regular variables occurring in clusters containing $X$, including $X$ itself. Put an arc $A\to B$ between distinct vertices if $X,A,B$ occur in a common cluster and $\operatorname{Hom}(B,A)\ne0$. Repeated names in the common-cluster requirement are identified.

**Fixed-variable lemma.** A stall witness avoiding $X$ exists exactly when $Y$ is reachable from $X$ in $G_X$. A stall witness avoiding $Y$ exists exactly when $Y$ is reachable from $X$ in $G_Y$.

**Proof.** For a given word, use the occurrence graph with just the first rule. This is the graph for legality of all the requested moves, by the proof of the proposition. If there is no path between the two specified initial occurrences, assign height one to all regular occurrences reachable from the initial occurrence of $X$ and zero to all other regular occurrences. Assign height one on transjectives. This defines a valid initial class by the degree bounds, with $p_X=1$ and $p_Y=0$, and gives a proper lift. Conversely a path forces $p_X\le p_Y$ among all lifts, even if other heights take arbitrary integer values. With $X$ fixed, recording each occurrence by its variable takes any such path to a walk in $G_X$. The analogous assertion holds with $Y$ fixed.

For the converse take a simple path $X=A_0\to A_1\to\cdots\to A_m=Y$ in $G_X$. For each arc choose a witnessing cluster $C_i$ containing $X,A_{i-1},A_i$. Visit $C_m,C_{m-1},\ldots,C_1$ in this order. Reach $C_m$ from the initial cluster keeping $X,Y$, and pass from $C_i$ to $C_{i-1}$ keeping $X,A_{i-1}$. Each of these connecting words exists by connectedness of the seeds containing specified variables. Thus every interior path vertex survives between the two uses of its comparison. Every lift would impose $p_X\le p_{A_1}\le\cdots\le p_Y$ on those occurrences. For $G_Y$ visit $C_1,\ldots,C_m$ in forward order, retaining $Y,A_i$ from $C_i$ to $C_{i+1}$. This also proves that the result is independent of the choice of initial cluster containing the two specified variables. $\square$ [Cao–Li, connectedness](https://arxiv.org/abs/1803.05281)

**Terminal comparisons.** For an endpoint inequality from $i\to k\to j$ of reference sum one, with $i,j$ both regular, the comparison $j\to i$ is already in the transitive closure of $G_X$ whenever $k$ differs from the fixed variable. Indeed if the endpoints are adjacent, the triangle winding gives degree one on $i\to j$ or degree zero on $j\to i$, so $j$ precedes $i$. If they are nonadjacent, mutation at $k$ creates $i\to j$ with degree one while retaining $X$. In either case apply the first-rule Hom description. This proves the same reachability criterion when requiring properness at every *other* direction at the endpoint. For the additional terminal comparisons through $X$, a path can be chosen to use at most one. If $i\to X$ has degree one, $X$ precedes $i$ already. Otherwise $i\to X$ has degree zero and $X\to j$ degree one. All arcs of the latter kind form a complete directed bipartite graph from these $j$ to these $i$, so one arc shortcuts from the tail of the first such arc to the head of the last. This gives the stated simplification for paths starting at $X$.

### Passing to a smaller hereditary category

Take regular modules $X,Y$ in the same cluster, with $\operatorname{Hom}(Y,X)=0$. The case of a nonzero Hom already gives the comparison. Use the hereditary category

$$\mathcal A={}^\perp X=\{M:\operatorname{Hom}(M,X)=\operatorname{Ext}^1(M,X)=0\}.$$

It contains $Y$ and has rank $n-1$. It is exact and extension closed. Write $\chi$ for the Euler pairing in the ambient hereditary category. In $\mathcal A$ draw an arrow $U\to V$ between distinct exceptional modules if $U\oplus V$ is rigid and $\operatorname{Hom}(U,V)\ne0$. These arrows follow the maps, reversing the comparison convention. All exceptional modules of $\mathcal A$ are allowed, regardless of their type in the smaller category. [Hubery, perpendicular categories](../papers/hubery-cluster-complex-0812.1475/main.tex#L412)

**Proposition.** A stall witness for $p_X\le p_Y$ avoiding $X$ exists if and only if a path in this graph leads from $Y$ to an exceptional $Z$ with $\chi(X,Z)<0$. The shortest graph distance to this set, plus one, equals the shortest path length from $X$ to $Y$ in $G_X$.

**Proof.** Reverse a shortest comparison path in $G_X$, obtaining nonzero maps

$$Y=M_0\longrightarrow\cdots\longrightarrow M_{d-1}\longrightarrow M_d\longrightarrow X.$$

Here $d\ge1$. Each $M_i$ is compatible with $X$, and consecutive modules are compatible. Shortestness gives $\operatorname{Hom}(M_i,X)=0$ for $i<d$, so these modules lie in $\mathcal A$. Put $b=\dim\operatorname{Hom}(M_d,X)>0$. The pair $(M_d,X)$ is exceptional, since rigidity kills both extension groups and the reverse Hom vanishes by acyclicity of the endomorphism quiver. Its coevaluation $M_d\to X^b$ is epic. Indeed the exceptional-pair mutation rule gives a monomorphism or an epimorphism, and the preceding nonzero map from $M_{d-1}$ is killed by coevaluation. Right mutation gives the exceptional pair $(X,Z)$ where $Z$ is the kernel. Thus $Z\in\mathcal A$ and $\chi(X,Z)=-b$. [Exceptional-pair mutation](../papers/hubery-krause-1310.1907/main.tex#L828)

Write $W=M_{d-1}$. Its nonzero map into $M_d$ factors through $Z$. Applying $\operatorname{Hom}(W,-)$ to the kernel sequence gives $\operatorname{Ext}^1(W,Z)=0$ since $\operatorname{Hom}(W,X)=\operatorname{Ext}^1(W,M_d)=0$. Applying $\operatorname{Hom}(-,W)$ gives $\operatorname{Ext}^1(Z,W)=0$ by heredity. Also $\chi(X,W)\ge0$ by compatibility. Replacing the last two maps with $W\to Z$ gives the required path of length $d$.

Conversely stop a shortest path at its first negative value. Every preceding module $W$ satisfies $\chi(X,W)\ge0$. For the exceptional pair $(X,W)$, forward Hom and forward extension cannot both be nonzero. Indeed a nonzero map is mono or epi by Happel–Ringel, so heredity and rigidity kill the forward extension group. Hence $\operatorname{Ext}^1(X,W)=0$. All these preceding modules are compatible with $X$. At the final module $Z$ we have $\operatorname{Hom}(X,Z)=0$ and $b=\dim\operatorname{Ext}^1(X,Z)>0$. Left mutation gives the universal extension

$$0\longrightarrow Z\longrightarrow M\longrightarrow X^b\longrightarrow0.$$

The module $M$ is exceptional and compatible with $X$ by universality and $Z\in\mathcal A$. For the predecessor $W$ of $Z$, compatibility with $M$ follows by applying both Hom functors to the sequence, using compatibility of $W$ with $X$ and $Z$. The composite $W\to Z\hookrightarrow M$ is nonzero. We now have maps from $Y$ through the preceding modules and $M$ to $X$. All modules on this chain are regular in the ambient category by separation of preprojectives, regulars and preinjectives. Each consecutive pair together with $X$ is rigid and can be completed to a cluster. Reversing the maps as comparison arrows proves the claimed converse and distance formula by the fixed-variable lemma. $\square$

**The zero immediately before the first negative.** Write $f(U)=\chi(X,U)$. If $W\to Z$ is a step with $f(W)\ge0>f(Z)$, then $f(W)=0$. Indeed a positive value would give a nonzero map $X\to W$, mono or epi by the exceptional-pair rule. In the epi case composition gives a nonzero map $X\to Z$, impossible. In the mono case apply $\operatorname{Hom}(-,Z)$ to the injection. Heredity gives a surjection from $\operatorname{Ext}^1(W,Z)=0$ onto the nonzero space $\operatorname{Ext}^1(X,Z)$. Thus $W$ is Hom- and extension-orthogonal to $X$ in both directions.

Consequently the smaller-category search may stop as soon as it reaches an exceptional $W$ in this two-sided perpendicular for which the two-comparison proposition below succeeds with endpoints $X,W$. Indeed the last step $W\to Z$ produces $W\to M\to X$ in a common cluster, and conversely any such two maps give the negative target by the kernel construction. Every earlier step is between nonnegative values of $f$. If $f(Y)>0$, a shortest comparison path from $X$ to $Y$ in $G_X$ has at least three arcs whenever it exists.

### Computing the hereditary presentation from the input

**Proposition.** From $B$ and the label $x$ of a regular variable one can compute, in polynomial bit time, an ambient hereditary presentation, a hereditary presentation of $\mathcal A={}^\perp X$, its simple classes in the ambient presentation, and the row $f$ on its simples. In the situation of the rank reduction the algorithm also gives the dimension vector of $Y$ there. Any ambient slice heart can be used for the rank reduction. Indeed the regular modules, their Hom spaces and compatibility are preserved under source and sink changes, so $G_X$ is independent of the choice.

The argument below gives the descent and bit bounds explicitly. It uses the integer sweeps of the project's shorter descent note and the endpoint argument formalized in `perm_of_nonneg`. We add a test on the recovered basis that identifies one hereditary section of the original category. [Integer descent](../dyadic-descent/shorter/main.tex) · [Endpoint lemma](../../lean/QuiverMutation/Paper/Descent/Complete.lean#L29)

**Initial lattice.** List the summands $T_i$ in reverse preprojective reference order. The matrix of the Euler form in this basis is $V=U^{-T}$ with both indices so permuted. Indeed $\chi(T_i,T_j)=(U^{-1})_{ji}$ in a sufficiently early section. This is an upper unitriangular matrix. The ordered summands form a full exceptional sequence by rigidity and triangularity. We know $V$ from the input, with polynomial bit length by upper unitriangular inversion. Write $V=L^TEL$ for this initially unknown realization in a hereditary section, so $E=I-N$ is an acyclic Euler matrix and $L$ has columns the classes of the summands. Section changes at sinks and sources are allowed throughout the ambient computation. They preserve the Euler pairing and the regular modules, with coordinates transported by the simple reflection. Under the corresponding derived equivalence, an exceptional sequence gives another exceptional sequence up to shifts. The classes of its terms are signed real roots. [Conventions](P11-TRANSJECTIVE.md#sections-and-the-two-reference-orders) · [Exceptional sequences and reflection exchanges](../papers/hubery-krause-1310.1907/main.tex#L826)

**Integer descent with a positive height.** Suppose first that we have an integer row $w$ in the input basis which is strictly positive on all simples of one hidden heart. The following descent returns its simple basis. It applies in arbitrary hereditary type, including disconnected systems. Orient the coordinate vectors to positive height, keeping permanent labels and an ordered list of slots. Use the symmetric pairing $V+V^T$. A zero pairing allows a swap. At a positive adjacent pairing $c$ let $v,u$ be the shorter and taller columns, in either slot order, of heights $A<F$. Require

$$A^2+F^2>cAF.$$

Exchange the two slots and replace $u$ by the positive-height sign of $u-cv$. For $c=2$ and $F<2A$ use instead, with the same exchange of slots,

$$\Delta=u-v,\qquad k=\lfloor A/(F-A)\rfloor,\qquad v'=v-k\Delta,\quad u'=\Delta-v'.$$

A trial fails at a zero height, a tied positive contact, a failed inequality, or a requested crossing with negative pairing. The compressed step is a sequence of signed exchanges since $v_{-1}=u$, $v_j=v-j\Delta$ and $v_{j+1}=-s_{v_j}v_{j-1}$, ending with $v_k,-v_{k+1}$. Each exchange preserves upper unitriangularity in the new order by substitution. All columns continue to be signed exceptional classes by the exceptional-pair mutation formulas.

Order the labels by increasing bit length of the current heights, then by label. Choose the first label $j$ with a positive pairing to some earlier label $i$, taking the closest such $i$ in slot distance with ties by label. If there is none, return the columns in slot order. Otherwise move the shorter endpoint towards and past the other, applying the crossing rule at each step and recomparing heights. End this sweep at once on a bit length drop. Recompute priorities and repeat.

To prove the gap and legality for a positive row, every oriented column is a positive root in the given heart. When $c=1$ the difference is a root, hence the heights differ. When $c\ge2$ take the real roots $z_0=u,z_1=v,z_{j+1}=cz_j-z_{j-1}$ in both directions, obtained by reflections and signs. Their heights satisfy

$$w(z_j)^2-w(z_{j-1})w(z_{j+1})=A^2+F^2-cAF.$$

If the right side were nonpositive, all heights would stay positive in both directions. But $s_u z_j=-z_{-j}$ would change the signs of infinitely many distinct positive roots, since the coefficient of $v$ strictly increases for $j\ge1$. A simple reflection changes only its own simple pair of signs, so any real-root reflection can change only finitely many. This also excludes ties. For the route, consider the terms $M,W,N'$ in that order with $M,N'$ the endpoints and $W$ any intervening term. A nonzero map $M\to N'$ exists by positivity of their pairing. It is mono if $M$ is shorter, epi if $N'$ is shorter, by Happel–Ringel and positive simple heights. In the first case $\operatorname{Ext}^1(M,W)$ is a quotient of $\operatorname{Ext}^1(N',W)=0$. In the second $\operatorname{Ext}^1(W,N')$ is a quotient of $\operatorname{Ext}^1(W,M)=0$. Thus the moving endpoint has nonnegative pairing with every intervening term.

Here is the sweep count, including for trials with arbitrary initial rows. Both division heights are below $F/2$. A sign reversal after subtraction requires $c\ge3$ and the gap then implies $F>2A$ and $cA-F<A^2/F$. Thus with no bit loss a positive crossing must be an ordinary subtraction with $F-cA>F/2$. This changes only the later priority label since $2A<F$. During a sweep any intervening label of earlier priority than $j$ can pass the moving endpoint only at pairing zero, by minimality of $j$ if $i$ moves and by nearness of $i$ if $j$ moves. Later labels cannot change the moving endpoint without a bit loss. The moving endpoint thus stays fixed up to interruption, justifying use of the route argument. A completed sweep without loss changes $j$ using $i$, and the next target cannot be earlier in priority.

Fix $j$ between losses and ignore all later labels. Only the selected crossings move $j$ in this restricted list. Earlier vectors stay fixed and can pass each other only at zero pairing. Suppose $i,j$ are the first pair to repeat. An intervening pivot nonorthogonal to $i$ cannot cross $i$, so on crossing $j$ it would be trapped between $i,j$. Escaping would require an earlier repeated pair. All intervening pivots are therefore orthogonal to $i$, preserving the negative pairing of $i,j$ left by the first crossing. This rules out the repeat. There are at most $\binom n2$ completed sweeps between losses, and the total losses are bounded by the sum of the input height bit lengths. Each sweep has fewer than $n$ crossings. Even on a failed trial the integer gap check and $F-A\ge1$ bound all accepted multipliers by twice the initial maximum height plus two. Thus the total bit cost is polynomial.

**Endpoint test.** Let $P$ be the returned matrix of columns and $E'=P^TVP$ its obtuse Euler matrix. If $LP\ge0$ in a single hidden heart then $LP$ is a permutation matrix. Indeed

$$E^{-1}=(LP)(E')^{-1}(LP)^T.$$

Both inverses are nonnegative with unit diagonal. Each row of $LP$ therefore has squared norm at most one, giving the claim by integral invertibility. In particular a trial using a row positive on that heart succeeds. More generally, suppose there is a real height row nonnegative on the simples of a single heart and **strictly** positive on the returned columns. Since each returned column is a signed real root in that heart, $LP\ge0$ there as well. We use this last test with exact algebraic signs on the output of each ambient integer trial.

**Ambient heights.** We give the construction, including why all comparisons with the output basis use a single heart. Put $c=-V^{-1}V^T$, let $\rho>1$ be its simple largest real eigenvalue, and choose positive vectors $\xi,\eta$ for the ambient Coxeter operator $\Phi=-E^{-1}E^T$ at $\rho,\rho^{-1}$. Put $a=\eta^TE,b=\xi^TE$. We use the Perron signs and $a\xi>0$ from the hereditary facts. [Perron functionals](../../writeup/acyclicity.tex#L273)

For each arrow $i\to j$ in the ambient quiver, $\theta_i=\eta_i/\xi_i$ satisfies $\theta_i<\theta_j<\rho^2\theta_i$. Here is the flow proof. The quantities $g_{ij}=\eta_i(\rho N+N^T)_{ij}\xi_j$ balance in both directions at totals $g_i=(1+\rho)\eta_i\xi_i$. On the arrow $g_{ji}/g_{ij}=\theta_j/(\rho\theta_i)$. If the largest ratio $T$ in either direction is at least $\rho$, write it $g_{ji}/g_{ij}$, interchanging labels if needed. Balance gives $g_i\ge Tg_{ij}+(g_i-g_{ij})/T$ and the same bound at $j$ by reversing the flows. Hence, for multiplicity $m$,

$$ (1+T)^2g_{ij}^2\le g_i g_j=(1+\rho)^2Tg_{ij}^2/(\rho m^2).$$

Monotonicity of $(1+T)^2/T$ for $T>1$ forces $T=\rho,m=1$ and equality throughout. Every other incident edge must then attain the opposite extreme. Propagation by connectedness gives the same two flow values on every edge and the same total at every vertex, forcing degree two everywhere. The symmetrized Euler form would be a graph Laplacian, contradicting wild type.

For each $u>0$ a single section has $a-ub$ nonnegative on its simples. Indeed reflecting at a sink changes the Euler orientation there, scaling only that coordinate of $\xi,\eta$ by $\rho,1/\rho$ respectively by their nullvector equations. This divides just its $\theta_i$ by $\rho^2$. The inverse source move multiplies it by $\rho^2$. The strict arrow inequalities persist. Lower maxima above $\rho^2u$ and then raise minima below $u$ until all ratios are in $[u,\rho^2u]$. Maxima are sinks and minima are sources, and each move advances one label towards that interval. With $h(u)=a-ub$ in the resulting basis, the nullvector equations give, counting arrows with multiplicity,

$$h_i(\theta_i)=\sum_{j\to i}\xi_j(\theta_i-\theta_j),\qquad
\rho h_i(\theta_i/\rho^2)=\sum_{i\to j}\xi_j(\theta_j-\theta_i).$$

Both are nonnegative and at least one is positive. Linearity proves the assertion. Between consecutive walls $\rho^{2\mathbb Z}\theta_i$ the same section works throughout with strict positivity. All these section changes are only for the proof.

Compute $K=-\operatorname{adj}(\rho I-c)^T V$. In a hidden basis,

$$K=L^TK_E L,\qquad K_E=-\alpha a^Tb,\qquad \alpha=\frac{(\det(zI-c))'|_{z=\rho}}{a\xi}>0.$$

This follows by the simple eigenprojection formula. Use $x$ as anchor and set $A=K_{\bullet x}^T$, $F=K_{x\bullet}$. Since $X$ is regular, $a[X]>0>b[X]$. Hence $A L^{-1}, F L^{-1}$ are positive multiples of $a,-b$ respectively. Each row $A+tF$ for $t>0$ has a section as above, since it rescales $a-ub$ with $u$ proportional to $t$. Thus testing $(A+tF)P>0$ proves that the output consists exactly of simples in one heart by the endpoint test.

**Scale and bit complexity.** Try $t=1+j(\rho^2-1)/(n+2)$ for $1\le j\le n+1$, optionally trying $t=1$ first. Around each of the $n+1$ interior values take a closed interval of radius $\delta=(\rho^2-1)/(3n+6)$. These intervals are disjoint and contained in $(1,\rho^2)$. Even after the common rescaling each wall progression hits this range at most once. Hence some trial has a common heart with strict positivity throughout its interval.

Use entrywise absolute sums and put

$$D=2+n+\|V\|_1+\|V^{-1}\|_1+\|\det(zI-c)\|_1,\qquad H=D^{8n}.$$

In the good section $\sum N_{ij}^2\le n+\operatorname{tr}\Phi$ by expanding $E^{-1}$. Every conjugate of $\rho$ has modulus at most $D$. For either form $W$ use $K_W=-W^T\operatorname{adj}(W+\rho W^T)W$, since $W+zW^T=(zI-c_W)^T W^T$. Cofactor expansion gives the entry bound $n^2D^2(n-1)!(2D^2)^{n-1}\le H$ in every embedding. Each nonzero entry has absolute value at least $H^{1-n}$ by its algebraic norm. The same argument applied to $\rho^2-1$ gives $\delta\ge H^{-1}$.

In this heart write $A'=AL^{-1},F'=FL^{-1}$ and $p=A'+tF'$. Rank one gives $A'_i F'_i=K_{xx}(K_E)_{ii}$. Both factors are nonzero by the Perron signs on real roots. Since $p_i\ge\delta |F'_i|$,

$$ H^{2-2n}\le |A'_i F'_i|\le (1+t/\delta)p_i^2/\delta\le H^4p_i^2.$$

Thus $p_i\ge H^{-n-1}$. Input heights have absolute value at most $H^2$, so sign coherence of the frame columns bounds $|L_{ij}|\le H^{n+3}$. The identity $L^{-1}=V^{-1}L^TE$ gives entries of modulus at most $H^{n+4}$. Round $S(A+tF)$ entrywise to integers within one for a power of two $S\ge H^{2n+6}$. In this heart the error after multiplying by $L^{-1}$ is at most $nH^{n+4}<S p_i$, giving a strictly positive integer height on its simples. The good trial therefore succeeds and passes the exact endpoint test. The implementation first tries smaller bit precisions by doubling the number of bits. It always checks the exact unrounded row on the final basis. Polynomial coefficient arithmetic, real-root isolation and polynomial sign determination suffice for the rounding and tests. The displayed bounds have polynomial bit lengths. [Real-root arithmetic](../../writeup/acyclicity.tex#L1499)

**Perpendicular computation.** In the recovered ambient heart the original signed classes have columns $P^{-1}$. Each regular variable stays a positive module under the section changes. Move $X$ to the front, right-mutating each term previously before it as $X$ moves left. The remaining signed classes in the original basis, in their old relative order, are

$$w_i=e_i-V_{ix}e_x\qquad(i\ne x).$$

For a term after $X$ the correction is zero. The exceptional-pair mutation rule applies also with shifted terms. Each $P^{-1}w_i$ has a single sign, since it is an exceptional object up to shift. Choosing its positive sign gives an exceptional sequence of modules in $\mathcal A$. The sequence is complete there, since $\mathcal A$ has rank $n-1$. In the signed basis the Euler matrix has entries $V_{ij}-V_{ix}V_{xj}$ and $f_i=V_{xi}-V_{ix}$. These signed data, including the Coxeter matrix, are already computable before either sweep.

Run the integer descent once on this shorter sequence with the sum of the ambient simple coordinates as height. This is strictly positive on all simples of $\mathcal A$ by exact inclusion. Its initial values have polynomial bit length by the bound on the ambient descent and inversion via minors. The endpoint lemma recovers the simple basis in $\mathcal A$. Write $S$ for its ambient column matrix. The output is $S^TES$ and $f=[X]^TES$. Solve $S y=[Y]$ by rational elimination for the requested $Y$. Its integrality follows from the simple basis. This proves the polynomial bound. $\square$

For the four-vertex layered example below the implementation recovers the contraction with two parallel arrows directly. For the five-vertex example its chosen section reverses the outer source 0. Contracting the simple at 2 commutes with this reversal, and restores the displayed contraction upon reversing 0 back. The check compares the entire simple embedding, Euler form, $Y$ and $f$ with the independently specified contractions. [Implementation](checks/p11_perp.py) · [Contractions and reproducible seeded checks](checks/p11_perp_check.py)

### Representing the target in the perpendicular category

Let $\tau$ denote translation in the original hereditary category. Write $T=\tau X$, $h=\dim\operatorname{Hom}(T,X)$, $e=\dim\operatorname{Ext}^1(T,X)$. Take the map $T\to X^h$ given by a basis of the Hom space and write $K,I,J$ for its kernel, image and cokernel. This construction allows arbitrary $h$ and $e$.

The injection $I\hookrightarrow X^h$ gives $\operatorname{Ext}^1(I,X)=0$ by rigidity of $X$ and heredity. The pullback $\operatorname{Hom}(I,X)\to\operatorname{Hom}(T,X)$ is injective by surjectivity onto the image and onto since every basis map factors through $I$. Applying $\operatorname{Hom}(-,X)$ to $0\to K\to T\to I\to0$ now gives

$$\operatorname{Hom}(K,X)=0,\qquad \operatorname{Ext}^1(K,X)\cong\operatorname{Ext}^1(T,X).$$

Use a basis of this extension space to construct

$$0\longrightarrow X^e\longrightarrow R\longrightarrow K\longrightarrow0.$$

The connecting map $\operatorname{Hom}(X^e,X)\to\operatorname{Ext}^1(K,X)$ is an isomorphism. Hence $R\in\mathcal A$. For $U\in\mathcal A$ the two defining vanishings identify $\operatorname{Hom}(U,R)$ with $\operatorname{Hom}(U,K)$, and every map $U\to T$ factors through $K$. By Auslander–Reiten duality,

$$\dim\operatorname{Ext}^1(X,U)=\dim\operatorname{Hom}(U,T)=\dim\operatorname{Hom}_{\mathcal A}(U,R).$$

For exceptional $U$ the exceptional-pair argument therefore gives

$$\max(0,-f(U))=\dim\operatorname{Hom}_{\mathcal A}(U,R).\tag{*}$$

In particular, a map to any one summand of $R$ suffices. In the special case $h=0$, $K=T$. Then $\operatorname{End}(R)\cong\operatorname{Hom}(R,T)\cong\operatorname{End}(T)$ as vector spaces, by the preceding calculation and $\operatorname{Hom}(X,T)=0$. Moreover $\chi(R,R)=-\chi(X,R)=1-e$. Thus for $h=0$ and $e>0$ this object is indecomposable and regular in $\mathcal A$, since transjectives are exceptional. The tests below use $(*)$ also for $h>0$.

### A finite test for transjective starting points in the smaller category

Let $\mathcal C$ be the connected component of $\mathcal A$ containing $Y$. Work with a hereditary quiver presentation of $\mathcal C$, and suppose it has infinite representation type. Put $d=\operatorname{rank}(\mathcal C)$, the number of simple modules in this component. This is the number of projective orbits in the repetition quiver and equals $n-1$ when $\mathcal A$ is connected. Write $\sigma$ for translation in $\mathcal C$. Only the summands of $R$ in $\mathcal C$ affect the test.

**Slice test.** For $Y=\sigma^{-a}P_j$, with $a\ge0$, examine the vertices reachable from $Y$ along preprojective arrows in the slices $\{\sigma^{-b}P_i\}_i$ with $a\le b\le a+d$. For $Y=\sigma^a I_j$, examine instead the reachable preinjectives $\{\sigma^b I_i\}_i$ with $\max(0,a-d)\le b\le a$. In either case the target set of the rank reduction is reachable exactly when one of the examined vertices has negative $f$.

**Proof.** In either component each Auslander–Reiten arrow gives a nonzero map between compatible modules. Indeed a nonzero extension between its ends in either direction would, by duality, yield a morphism to a translate. In the repetition quiver a path to that translate would close a directed cycle using the original or the companion mesh arrow, or the path from a translate to the original vertex. More explicitly, for $U\to V$ the possible Hom spaces are $\operatorname{Hom}(U,\sigma V)$ and $\operatorname{Hom}(V,\sigma U)$. The arrows $\sigma V\to U$ and $U\to V$ and a path $\sigma U\rightsquigarrow U$ exclude both. Nonzero morphisms within a transjective component imply directed paths. [Hereditary facts and conventions](../../writeup/acyclicity.tex#L260)

In the direction of the arrows, a step either stays at the same slice index or advances by one, increasing the index for preprojectives and decreasing it for preinjectives. To reach any specified orbit, follow an undirected simple path of at most $d-1$ edges in the connected underlying quiver. Each edge can be followed in the desired direction using an arrow within a slice or one to the next slice. To complete $d$ advances use the length-two mesh paths from a vertex to its inverse translate. Such paths exist in every orbit because the component is connected with at least two vertices. Thus all vertices of the last slice are reachable after $d$ advances, whenever that slice exists. All these arrows are allowed in the smaller-category graph. Stop at the first negative $f$ if it occurs before the end, so all preceding vertices are compatible with $X$ by the rank reduction.

Suppose a path to an exceptional negative vertex exists. By $(*)$ it extends by a nonzero map to some indecomposable summand $V$ of $R$. For preprojective $Y$, if $V$ is preprojective at level $b<a+d$, every map on this path is between preprojectives by separation. The resulting path in the repetition quiver reaches $V$ inside the tested window, and $(*)$ applies to $V$ itself. Otherwise $\sigma^{a+d}V$ is a nonzero module, whether $V$ is a later preprojective, a regular module or a preinjective. Some coordinate is positive. By translation in the derived category this gives

$$\operatorname{Hom}(\sigma^{-a-d}P_i,V)\cong\operatorname{Hom}(P_i,\sigma^{a+d}V)\ne0$$

for some $i$, as required by $(*)$.

For preinjective $Y$ all members of the path, including $V$, must be preinjective by separation. Write $V=\sigma^b I_u$. Levels weakly decrease. If $b\ge a-d$ the repetition path to $V$ lies in the window. Otherwise $a-d>b\ge0$. Applying $\sigma^{-b}$ in the derived category to both variables leaves two modules and gives

$$\dim\operatorname{Hom}(\sigma^{a-d}I_i,\sigma^b I_u)=\dim\operatorname{Hom}(\sigma^{a-d-b}I_i,I_u)=(\dim\sigma^{a-d-b}I_i)_u.$$

These numbers cannot all vanish, since the injective classes form a basis and the Coxeter operator is invertible. Thus a reachable vertex of the last slice has negative $f$. This proves the slice test. Given the hereditary presentation, the starting level and the values of $f$ on its slice, one needs only $O(d^2)$ vertices and at most $d$ iterations of the Coxeter matrix or its inverse to obtain all required values. $\square$

### Recovering the slice index in polynomial bit time

The presentation algorithm supplies the Euler matrix $E_0$ of the smaller component and the simple coordinates $y=[Y]$. The following details allow a binary index in the slice test. Write $\Psi=-E_0^{-1}E_0^T$. Determine the representation type by the inertia of $E_0+E_0^T$. In infinite type a preprojective $Y=\sigma^{-a}P_j$ has $\Psi^k y$ nonnegative for $0\le k\le a$ and nonpositive for all $k>a$, since crossing a projective produces an injective shifted by $-1$. The preinjective test uses $\Psi^{-1}$ instead. All translates of a regular module stay nonnegative.

In wild type use $v^+,v^->0$ for the positive eigenvectors at $\rho,\rho^{-1}$ of $\Psi$. The signs of $(\chi(v^-,y),\chi(v^+,y))$ are $(-,-)$ for preprojectives, $(+,+)$ for preinjectives and $(+,-)$ for regulars by the Perron functionals lemma. For a preprojective,

$$\rho^a=\left|\chi(v^+,y)/\chi(v^+,P_j)\right|.$$

There is an identical ratio with $v^-$ and $I_j$ for a preinjective. Take the two vectors from nonzero columns of $\operatorname{adj}(\rho I-\Psi)$ and $\operatorname{adj}(\rho I-\Psi^{-1})$, changing signs for positivity. Put $D=2+d+\|E_0\|_1+\|E_0^{-1}\|_1+\|\Psi\|_1+\|\Psi^{-1}\|_1+\|y\|_1$, using entrywise absolute sums. Each conjugate of $\rho$ has modulus at most $D$ by the matrix norm bound. Each numerator and denominator is a nonzero algebraic integer with all conjugates bounded by $H=D^2(d-1)!(2D)^{d-1}$ by minors and the projective and injective column formulas. Thus $|\chi(v^+,P_j)|\ge H^{1-d}$, and likewise $|\chi(v^-,I_j)|\ge H^{1-d}$ by the nonzero integral norm. It follows that $a\log\rho\le d\log H$. Also $\rho-1\ge(D+1)^{1-d}$ by the same norm argument, so $\log(2+a)$ is polynomially bounded.

In affine type use the primitive positive radical vector $\delta$. The sign of $\chi(\delta,y)$ is negative for preprojectives, positive for preinjectives and zero for regulars. Here is a verification with a size bound. On the lattice modulo $\delta$ the positive definite form has finite integral isometry group. The action there has order dividing $q=\operatorname{lcm}(1,\ldots,2d^2)$, since each eigenvalue is a root of unity of degree at most $d$ and $\varphi(m)\ge\sqrt{m/2}$ by the prime factor formula. Consequently $\Psi^q=I+\delta\lambda$ with an integral row $\lambda$ annihilating $\delta$. This row is nonzero since $\Psi^q[P_i]$ is negative for every projective. It is proportional to $\chi(\delta,-)$ since both are fixed rows and $\ker(\Psi-I)$ is one-dimensional. The assertions on signs follow by evaluation at the projectives and injectives, and by two-sided nonnegativity for regulars. For either transjective case write $a=mq+r$, $0\le r<q$. In the preprojective case $y=\Psi^{-r}[P_j]-m\lambda([P_j])\delta$, with the coefficient of $m\delta$ at least one. Dually $y=\Psi^r[I_j]+m\lambda([I_j])\delta$ in the preinjective case, again with positive coefficient. Thus $m\le\max y_i$ and the index has polynomial bit length.

For either type, double the exponent in the relevant direction until reaching a negative class, then binary search for $a$. At exponent $a$ the projective or injective vector identifies $j$ by the unit coordinate of $E_0^T[P_j]$ or $E_0[I_j]$. To bound arithmetic in the doubling and search, let $M=\Psi^{\pm1}$ and $r$ its spectral radius. In a unitary triangularization of $M$, the strictly upper part has norm at most $2\|M\|_2$. Any product interleaving diagonal factors with $d$ strictly upper factors vanishes. Thus

$$\|M^k\|_2\le r^k\sum_{i=0}^{d-1}\binom{k}{i}(2\|M\|_2)^i.$$

For $k\le 2(a+1)$ this has polynomial bit length, since $r=1$ in affine type and $a\log r$ is polynomially bounded in wild type. This proves the bit bound for all powers needed, including the starting slice. The final $d$ iterations also have polynomial bit cost. Thus the slice test, including index recovery, is polynomial directly from the initial matrix and the two specified labels.

### Finite and affine components

For Dynkin $\mathcal C$ use its finite Auslander–Reiten quiver. Every irreducible arrow is an allowed step by the same argument as in the slice test, taking a translate of a projective to be zero in the module category. Every nonzero map between distinct indecomposables factors through a path in this quiver in the sense that at least one such path exists. Thus test $f$ on all successors of $Y$. The standard Dynkin description uses the positive vertices of the repetition quiver starting with the projectives and ending at the injectives. Generate the columns of $\Psi^{-b}E_0^{-T}$, stopping each orbit at its first negative vector. The number of indecomposables is the number of positive roots, $O(d^2)$ by the Dynkin list. This gives polynomial bit time. [Dynkin description and hereditary conventions](../../writeup/acyclicity.tex#L258)

For affine $\mathcal C$ it remains to treat regular $Y$. We use the standard structure theorem for Euclidean hereditary algebras. Regulars form mutually Hom-orthogonal standard tubes. In a tube of rank $r$ the exceptional modules have quasi-lengths $1,\ldots,r-1$. The mouth classes $w_j$ are cycled by $\Psi$ and sum to $\delta$. A module of quasi-length $l$ has class the sum of $l$ consecutive mouth classes. Its least positive period is $r$, and $r\le d$. These facts also follow from the cyclic uniserial model of the tube and the usual Euclidean root description. [Ringel, *Tame algebras and integral quadratic forms*, §3](https://doi.org/10.1007/BFb0072870)

**Preinjective growth lemma.** A preinjective summand of $R$ in this affine component forces $f(\delta)<0$. In fact, for each $i$ and residue class modulo $q$, $f(\sigma^b I_i)$ tends linearly to minus infinity as $b$ increases through that residue class. Conversely $f(\delta)<0$ implies this growth and gives a compatible step from the regular $Y$ to a negative preinjective.

**Proof.** For a summand $V=\sigma^a I_u$ of $R$ and $b\ge a$,

$$\dim\operatorname{Hom}(\sigma^b I_i,V)=(\dim\sigma^{b-a}I_i)_u.$$

Increasing $b$ by $q$ adds $\lambda([I_i])\delta_u>0$ to this coordinate, by the index calculation above. Equation $(*)$ bounds $\max(0,-f(\sigma^b I_i))$ from below by that coordinate. Since advancing $b$ by $q$ adds $\lambda([I_i])f(\delta)$ to $f(\sigma^b I_i)$, its slope must be negative. The same exact increment gives the growth whenever $f(\delta)<0$.

Choose $i$ with $\delta_i=1$. The nonnegative periodic sequence $z_b=(\Psi^{-b}y)_i$ has sum $l$ over a period $r$, with $0<l<r$. Hence for arbitrarily large $b$ we have $z_b>0$ and $z_{b+1}=0$. Translation and duality give

$$\begin{aligned}
\dim\operatorname{Hom}(Y,\sigma^b I_i)&=\dim\operatorname{Hom}(\sigma^{-b}Y,I_i)=z_b,\\
\dim\operatorname{Ext}^1(\sigma^b I_i,Y)&=\dim\operatorname{Hom}(Y,\sigma^{b+1}I_i)=z_{b+1}.
\end{aligned}$$

The forward extension vanishes by separation since $\operatorname{Hom}(\sigma^b I_i,\sigma Y)=0$. Thus a sufficiently late such $b$ gives a compatible step to a negative vertex. $\square$

**Affine test.** There is a path to a negative vertex exactly when $f(\delta)<0$, or when $r\ge3$ and some mouth class of the tube of $Y$ has negative value.

Indeed any path leaving the tube goes to preinjectives and stays there. By $(*)$ a negative preinjective must map to a preinjective summand of $R$ by separation. The growth lemma therefore handles all such paths. For $r\ge3$ the arrows in the tube between successive quasi-lengths at most $r-1$ give compatible steps. For an epimorphism from the longer term $A$ to the shorter $B$ there is an injection $\sigma B\to A$. Rigidity of $A$ gives $\operatorname{Ext}^1(A,B)=0$ by the epimorphism. Also $\operatorname{Hom}(A,\sigma B)=0$ by the injection and the brick property of $A$, giving the reverse vanishing. For the injection use the dual argument. Thus one can descend to the mouth, pass between consecutive mouth terms through quasi-length two, and ascend to every exceptional object in the tube. Additivity of $f$ on sums of mouth classes proves the test. For $r=2$ the only reachable regular is $Y$, since the two distinct mouth terms are Hom-orthogonal and $Y$ already satisfies $f(Y)\ge0$.

To implement the test find the period $r$ by successive translations of $y$, then solve $\sum_{j=0}^{r-1}\Psi^j y=l\delta$. Enumerate the positive real roots of defect zero strictly below $\delta$. At a vertex $i$ with $\delta_i=1$ the finite Dynkin deletion supplies all such roots with coordinate $i$ zero. For those with coordinate one take complements in $\delta$ since $\delta-w$ has the same Euler norm as $w$. Retain nonzero candidates with nonnegative coordinates strictly below $\delta$ in the partial order and defect zero. Each is the class of a regular indecomposable by the Euclidean classification. This gives $O(d^2)$ candidates. Choose one $w$ of period $r$ satisfying

$$\sum_{j=0}^{r-1}\Psi^j w=\delta,\qquad \sum_{j=0}^{l-1}\Psi^j w=y.$$

The first sum forces quasi-length one. Such candidates exist, and each belongs to the correct tube by the second sum and uniqueness of the indecomposable of a real root. Use the translates of a retained candidate as the mouth classes. This calculation is polynomial by the rank bound on periods and the finite root count. $\square$

### Regular starting points and a zero dominant coefficient

Now suppose $\mathcal C$ is wild and $Y$ is regular in $\mathcal C$. Write $\Psi$ for the Coxeter operator there, $y=[Y]$, $M=\Psi^{-1}$ and $\rho>1$ for the simple strictly dominant eigenvalue of $M$. Set

$$L=\lim_{k\to\infty}\rho^{-k} f(M^k y).$$

**Sign test.** A nonnegative $L$, including zero, excludes a stall witness avoiding $X$. If $L<0$ and $\operatorname{Hom}_{\mathcal C}(Y,\sigma^2Y)=0$, such a witness exists. More generally when $L<0$ it suffices to be able to reach a regular exceptional $W$ in the smaller graph satisfying $\operatorname{Hom}_{\mathcal C}(W,\sigma^2 W)=0$.

**Proof.** If every summand of $R$ in $\mathcal C$ is preprojective, separation excludes a map from any successor of $Y$ to $R$. This includes all $\sigma^{-k}Y$ as possible sources of maps to $R$, since they are regular. Thus reachability fails and $L\ge0$ by $(*)$.

Otherwise choose a regular or preinjective summand $V$ in this component. For the Euler form $\chi_{\mathcal C}$ the limit

$$\lim_{k\to\infty}\rho^{-k}\chi_{\mathcal C}(M^k y,V)=\lim_{k\to\infty}\rho^{-k}\chi_{\mathcal C}(y,\Psi^k[V])$$

is strictly positive. In fact $\rho^{-k}\Psi^k[V]$ tends to a strictly positive multiple of the positive $\rho$-eigenvector $v^+$ of $\Psi$, by the Perron functionals for regular and preinjective modules. Also $\chi_{\mathcal C}(y,v^+)=-\rho^{-1}\chi_{\mathcal C}(v^+,y)>0$ by the regular sign rule. The Hom dimension dominates the Euler value, so $(*)$ forces $L<0$. This also works with $Y$ replaced by any regular exceptional $W$ in the component. Thus a vanishing dominant coefficient already decides the negative case of reachability. [Perron functionals](../../writeup/acyclicity.tex#L273)

For a regular exceptional $W$ as in the sign test consider the almost split sequence

$$0\longrightarrow W\longrightarrow B\longrightarrow\sigma^{-1}W\longrightarrow0.$$

The forward extension group of its end terms vanishes by the stated Hom condition and duality. The reverse extension space has dimension one by duality and exceptionality, and the sequence spans it. Applying Hom in both directions now shows $\operatorname{Ext}^1(W,B)=\operatorname{Ext}^1(B,W)=\operatorname{Ext}^1(\sigma^{-1}W,B)=\operatorname{Ext}^1(B,\sigma^{-1}W)=0$. In the two connecting maps the respective identities map onto the extension class. Consequently $B$ is rigid. Any indecomposable summand of $B$ gives a pair of graph steps from $W$ to $\sigma^{-1}W$ by minimality of the almost split maps. The hypothesis is invariant under translation, so all $\sigma^{-k}W$ are reachable. Their $f$-values are eventually negative. $\square$

### Reaching the quasi-top

Suppose $L<0$ and a regular exceptional module $U$ of quasi-length at least two is reachable in the smaller graph. This includes $U=Y$. Then the negative target is reachable.

Write $U=[l]W$ for the module of quasi-length $l$ with quasi-top $W$. In the regular component $\mathbb ZA_\infty$ there are epimorphisms $[i]W\to[i-1]W$ and monomorphisms $\sigma[i-1]W\to[i]W$ for $2\le i\le l$. Here $[1]W=W$. The two arrows at $i=2$ form the almost split sequence $0\to\sigma W\to[2]W\to W\to0$. These are the standard wing maps. [Kerner, *Endomorphism rings of regular modules over wild hereditary algebras*, §§1–2](https://www.impan.pl/shop/en/publication/transaction/download/product/87692)

Set $A=[i]W$, $B=[i-1]W$ and assume $A$ exceptional. The epimorphism gives $\operatorname{Ext}^1(A,B)=0$. The injection $\sigma B\to A$ and the brick property of $A$ force $\operatorname{Hom}(A,\sigma B)=0$, since the image of the injection is proper. Thus $\operatorname{Ext}^1(B,A)=0$. The epimorphism now gives $\operatorname{Ext}^1(B,B)=0$ too. Induction shows that the whole chain down to $W$ consists of allowed steps. Moreover $\operatorname{Ext}^1(\sigma W,W)$ is a quotient of $\operatorname{Ext}^1([2]W,[2]W)=0$ by heredity, using the injection and epimorphism at $i=2$. This is the required vanishing $\operatorname{Hom}(W,\sigma^2W)=0$ by duality. Apply the sign test.

In particular, if $L<0$ but the negative target is unreachable, **every** reachable regular exceptional $U$ is quasi-simple and satisfies $\chi_{\mathcal C}(U,\sigma^2U)>0$. Indeed a quasi-simple brick has $\operatorname{Hom}(U,\sigma^{-1}U)=0$ by Kerner's Lemma 2.1, giving $\operatorname{Ext}^1(U,\sigma^2U)=0$ by translation and duality. The Hom space to $\sigma^2U$ must then be nonzero by the sign test. Thus $L<0$ and $\chi_{\mathcal C}(y,\Psi^2y)\le0$ give a sufficient test using just the computed matrices.

### Why the regular converse needs a further condition

Take the acyclic root with five unit arrows $l\to x$, $l\to y$, $x\to r$, $y\to r$, $l\to r$. Mutate $x,y$ and use the order $(x,l,r,y)$. The [layer theorem](P11-LAYERS.md) gives TLP and identifies $X=S_x,Y=S_y$ as compatible regular variables with $p_X=1,p_Y=0$. Thus the negative target is unreachable in the smaller graph.

An object of ${}^\perp X$ has an invertible map at $l\to x$. Indeed vanishing Hom gives surjectivity, and the Euler pairing gives equal dimensions. Identify the spaces there to obtain the quiver $l\to y\to r$ with two further arrows $l\to r$, one from the composite through $x$. In these coordinates $f(z)=z_l-z_r$ and $Y$ is the middle simple. The smaller quiver is wild, and $Y$ is regular there by the same invariant cone calculation as for the [interior simples](#a-case-where-the-unique-solution-in-the-perpendicular-category-is-regular), with shortcut multiplicity two. Explicitly its Coxeter matrix is

$$\Psi=\begin{pmatrix}6&2&-3\\3&0&-1\\2&1&-1\end{pmatrix}.$$

It preserves $z\ge0$, $z_l\ge z_r$, and its inverse interchanges the roles of $l,r$. Its characteristic polynomial is $(t+1)(t^2-6t+1)$. The sequence $u_k=f(\Psi^{-k}[Y])$ begins $0,-1,-6$, and the characteristic polynomial gives $u_{k+2}=6u_{k+1}-u_k$ by induction. Hence $L=-1/(4\sqrt2)<0$. On the other hand $\chi_{\mathcal C}(Y,\sigma^2Y)=2$, giving a nonzero Hom space. This example has unreachable negative values even one translate away from $Y$.

### Computing the coefficient and a sufficient index

The spectral sign needs only integer matrices and real algebraic sign determination. In an integral basis let

$$D(z)=\det(zI-M),\qquad P(z)=f\operatorname{adj}(zI-M)y.$$

The simple eigenvalue formula gives $L=P(\rho)/D'(\rho)$. Isolating the largest real root and determining this sign take polynomial bit time in the supplied matrices and vectors. One can use the same real-root arithmetic as in [SELECT](../../writeup/acyclicity.tex#L1499).

For an explicit index when $L<0$, let $B_0\ge2$ bound all absolute entries of $M,f,y$ and put

$$K=d B_0+2,\qquad \epsilon=(2K^2)^{-d^4-1},\qquad P_0=d^2B_0^2(d-1)!(2K)^{d-1}.$$

All roots of $D$ have absolute value at most $K$. The squared moduli of eigenvalues occur among the roots of the characteristic polynomial of $M\otimes M$. Its monic squarefree part has degree at most $d^2$ and nonzero integral discriminant. Bounding every other factor of the discriminant by the corresponding power of $2K^2$ gives a gap at least $\epsilon$ between $\rho$ and the second largest modulus $r_2$, after division by $\rho+r_2\le 2K$. On the circle of radius $s=(\rho+r_2)/2$ we have $|D(z)|\ge(\epsilon/2)^d$ and $|P(z)|\le P_0$. The algebraic norm of $P(\rho)$ is a nonzero integer and the other conjugates have absolute value at most $P_0$. Therefore $|L|\ge P_0^{1-d}/(2K)^{d-1}$.

Integrating $z^kP(z)/D(z)$ first on a large circle and then on this smaller one gives

$$|f(M^k y)-\rho^k L|\le K s^k P_0(2/\epsilon)^d.$$

Indeed the coefficient of $z^{-1}$ at infinity is $f(M^k y)$ and the only pole crossed contributes $\rho^k L$. Since $s/\rho\le1-\epsilon/(2K)$, every integer

$$ k\ge \left\lceil\frac{2K}{\epsilon}\right\rceil\left(1+\left\lceil\log_2\big(KP_0^d(2/\epsilon)^d(2K)^{d-1}\big)\right\rceil\right)$$

has $f(M^k y)<0$. This sufficient index has polynomial bit length. The sign test itself uses only $P(\rho)$ and $D'(\rho)$.

### Compatible maps between distinct regular components

In the rank-five search with seed 132, nine ordered pairs left open by the spectral tests had a stall witness of length at most five, including one empty word. For each of these pairs one can reach $f<0$ using only quasi-simple modules in the smaller wild category. Every step changes Auslander–Reiten component. The table gives all ten steps, following the maps in $\mathcal A={}^\perp X$. Input numbers count the qualifying matrices starting at one. Labels start at zero. [Search and sampling rule](checks/p11_fixed_compare.py) · [Reconstruction and exact dimension checks](checks/p11_fixed_paths.py)

Write $q(V)=\chi_{\mathcal A}(V,\sigma^2 V)$. In each row $U\to V$ is a step of the indicated path. The three dimension columns give $\dim\operatorname{Hom}(U,V)$, $\dim\operatorname{Ext}^1(U,V)$ and $\dim\operatorname{Ext}^1(V,U)$. In every row $\dim\operatorname{Hom}(V,U)=0$.

| Input | $(x,y)$ | Stall word | Step | $q(U),q(V)$ | Hom | Ext forward | Ext reverse | $f(U),f(V)$ |
|---:|:---:|:---:|:---:|---:|---:|---:|---:|---:|
| 21 | $(2,4)$ | $(1,3)$ | $Y\to Z$ | $8,390$ | 2 | 0 | 0 | $0,-1$ |
| 29 | $(4,1)$ | $(0,3)$ | $Y\to Z$ | $210,1402869$ | 3 | 0 | 0 | $0,-8$ |
| 34 | $(1,3)$ | $(0,4,0)$ | $Y\to Z$ | $3,34$ | 1 | 0 | 0 | $0,-1$ |
| 35 | $(1,3)$ | $(4,2,0,4)$ | $Y\to Z$ | $3,22$ | 1 | 0 | 0 | $0,-1$ |
| 35 | $(1,4)$ | $(4,2,0,4)$ | $Y\to W$ | $48,3$ | 1 | 0 | 0 | $1,0$ |
| 35 | $(1,4)$ | $(4,2,0,4)$ | $W\to Z$ | $3,22$ | 1 | 0 | 0 | $0,-1$ |
| 35 | $(3,1)$ | $()$ | $Y\to Z$ | $1,38$ | 1 | 0 | 0 | $0,-1$ |
| 49 | $(1,4)$ | $(3)$ | $Y\to Z$ | $2,410$ | 1 | 0 | 0 | $0,-3$ |
| 49 | $(4,1)$ | $(0,2)$ | $Y\to Z$ | $64,96$ | 1 | 0 | 0 | $0,-1$ |
| 49 | $(4,2)$ | $(0)$ | $Y\to Z$ | $12,28$ | 1 | 0 | 0 | $0,-1$ |

**Verification.** The checker transports signed summand classes along the word, testing their full Euler matrix against the inverse companion at every time. It reverses a shortest Hom path between the two initial occurrences. All terms before the last map to $X$ coexist with $X$. The terms preceding its source have zero right pairing with $X$, as the checker verifies. Thus the kernel construction of the rank reduction applies. The checker subtracts $\chi(M,X)[X]$ from the source $M$ of that last map and expresses the path in the computed simple basis of $\mathcal A$.

The two Perron signs certify regularity for each term. The quasi-length bound for regular exceptional modules in rank four gives quasi-length at most two. At length two the vector $v$ has the form $(I+\Psi)u$ with $u$ a nonnegative integral quasi-simple vector. In each case $I+\Psi$ is invertible and the unique solution has a negative or nonintegral coordinate. This leaves quasi-length one. Two quasi-simples in one component are translates, so their $q$ values agree by invariance of the Euler form. The differing entries in each row certify the component changes. [Quasi-length bound](../papers/buan-reiten-affine-math0507113/br.tex#L121)

The dimension check uses the differential $(F_i)_i\mapsto(V_e F_i-F_j U_e)_{e:i\to j}$. Its kernel and cokernel compute Hom and Ext. For each step, in both directions, a specialization modulo 1009 attains the smaller of the row and column counts as rank. A minor nonzero modulo 1009 gives a nonzero polynomial over $\mathbb Q$. The two exceptional classes have dense open orbits, so this rank is attained by the exceptional representatives in characteristic zero. The compatibility and Euler calculation above also give the step dimensions directly.

In input 35 with $(x,y)=(1,4)$ the three dimension vectors are $(1,2,1,4),(1,0,0,1),(2,0,1,1)$. The first map is epic and the second monic by Happel–Ringel and the total dimensions. Their composite is nonzero. The forward differential for $Y,Z$ therefore has rank at most six on its seven-dimensional domain. A minor of order six attains this bound. The resulting direct dimensions are

$$
(\dim\operatorname{Hom}(Y,Z),\dim\operatorname{Ext}^1(Y,Z))=(1,3),\qquad
(\dim\operatorname{Hom}(Z,Y),\dim\operatorname{Ext}^1(Z,Y))=(0,7).
$$

Thus $Y,Z$ are incompatible. More generally $f(Y)=1$ forces every path from this $Y$ to a negative target to take at least two steps by the zero-predecessor lemma. The displayed path attains that minimum. The other eight paths start at zero and reach a negative value in one step.

A separate sample conditioned on a positive translation verdict and a nonempty set of starting classes used seeds 451 and 452. All 15 rank-five and 12 rank-six pairs had common stalls by length seven. The search selects the sample before testing words and retains every available lift. [Conditioned sample](checks/p11_fixed_sample.py)

### The four-letter failure and a five-letter stall

Take the [five-vertex example in §4(b) of P11](P11-TLP-GENERAL.md#4-barriers-all-example-verified-exactly), with order $(0,2,3,4,1)$. Use its acyclic root obtained by $(1,2)$, with arrows $03,04,12,14,24,31$ of weights $2,3,1,1,1,1$, respectively. Labels $2$ and $1$ initially carry regular variables $X$ and $Y$ with heights one and zero. The word $(3,1,3,0,4)$ retains $X$. In the table, birth time zero denotes an initial variable. The vector coordinates follow the acyclic root's numerical labels.

| Variable | Label | Birth time | Dimension vector |
|---|---:|---:|---|
| $X$ | 2 | 0 | $(0,0,1,0,0)$ |
| $A$ | 4 | 5 | $(3,0,1,6,1)$ |
| $B$ | 1 | 2 | $(0,0,0,1,0)$ |
| $C$ | 3 | 1 | $(0,1,1,1,0)$ |
| $Y$ | 1 | 0 | $(0,1,1,0,0)$ |

The path is $X\to A\to B\to C\to Y$. The comparisons occur at times $5,5,2,1$, respectively. The four Hom dimensions are $1,6,1,1$ by the Euler form. For direct verification, start with principal coefficients at the acyclic root and first use $(2,1)$ to reach the example. The vectors in the table are the indicated columns of $-E^{-T}C_t^{-T}$ at their birth times, with $C_t$ the coefficient matrix. At time four the reference two-path $1\to4\to2$ has sum one, which already imposes $p_X\le p_B$ for an LP endpoint. At time five the two comparisons through $A$ impose it by incidence degrees alone.

In the smaller hereditary category this becomes $Y\to C\to B\to Z$ with $[Z]=[A]-[X]=(3,0,0,6,1)^T$. Indeed $Y,C,B$ have zero Euler pairing on the right with $X$ and coexist with it, and the map from $B$ shows that the coevaluation $A\to X$ is epic. On $Y,C,B,Z$ in that order the values of $f$ are $1,1,0,-1$.

### The two endpoint components do not contain a witnessing path

In this example every path from $X$ to $Y$ in $G_X$ visits an Auslander–Reiten component other than those of $X$ and $Y$. We prove this for the union of the two **entire** components.

Use the Euler matrix $E$ of the acyclic root above and put $\Phi=-E^{-1}E^T$. Its characteristic polynomial is

$$f(t)=t^5-25t^4-15t^3-15t^2-25t+1.$$

First, the five vectors in the table represent regular modules. Here is an arithmetic check. For each column $v$ in the table and $P=\Phi,\Phi^{-1}$, direct multiplication gives $Pv\ge0$, $P^2v\ge v,Pv$ and $P^{k+1}v\ge P^kv$ for $k=2,3$. Indeed the smallest coordinate of each of the four differences $P^2v-v,P^2v-Pv,P^3v-P^2v,P^4v-P^3v$ is nonnegative. Since $f$ is reciprocal, in both directions

$$P^{m+5}v=25P^{m+4}v+15P^{m+3}v+15P^{m+2}v+25P^{m+1}v-P^mv.$$

Induction keeps all columns nonnegative. A preprojective or preinjective module would acquire a negative class when translated past its projective or injective boundary. The table entries come from cluster summands and have nonzero nonnegative class, so they are modules and the test proves regularity.

Recall that a wild hereditary regular component has shape $\mathbb Z A_\infty$. For a mouth module $U$ the dimension vectors at quasi-length $l$ are precisely the translates of $\sum_{j=0}^{l-1}\Phi^j[U]$. Indeed additivity on the almost split sequences gives $v_{l+1}=v_l+\Phi v_l-\Phi v_{l-1}$ with $v_0=0$ and $v_1=[U]$, choosing the indexing along a ray. In our root there is an edge of weight three, so the quiver is wild. [Buan–Reiten, regular components](../papers/buan-reiten-affine-math0507113/br.tex#L108)

The module $X$ is simple. For $Y$ to have quasi-length at least two, the sum formula and total dimension two would require two consecutive translates of dimension vectors $e_1,e_2$ in some order. But $\Phi e_1=(7,2,2,2,1)^T$ and $\Phi e_2=(5,1,0,1,1)^T$. Thus both endpoints have quasi-length one.

Let $a_m(U,V)=\chi(U,\tau^m V)$ for these two mouth modules. Multiplication gives the following initial data.

| $(U,V)$ | $a_0$ | $a_1$ | $a_2$ | $a_3$ | $a_4$ |
|---|---:|---:|---:|---:|---:|
| $(X,X)$ | 1 | −1 | 1 | 15 | 401 |
| $(X,Y)$ | 1 | 0 | 1 | 39 | 1016 |
| $(Y,X)$ | 0 | −1 | 1 | 24 | 601 |
| $(Y,Y)$ | 1 | −1 | 1 | 60 | 1526 |

Each row satisfies the recurrence with polynomial $f$. Substitution gives $a_5>a_4$ and $a_6>a_5$. From then on the term $25a_{m+4}-a_m$ alone exceeds $a_{m+4}$, proving positivity at every index $m\ge2$.

For $U=X,Y$, the Euler norm at quasi-length $l$ is

$$l+\sum_{j=1}^{l-1}(l-j)\big(a_j(U,U)-a_{j+1}(U,U)\big)=1-\sum_{j=2}^l a_j(U,U).$$

Here we used $\chi(v,w)=-\chi(w,\Phi v)$ and invariance under $\Phi$. For $l\ge2$ this norm is at most zero, whereas a rigid indecomposable has positive norm. Hence only mouth modules can occur as cluster variables from these components.

For $V=X,Y$ and $m\ge1$ the Euler value $\chi(\tau^m V,X)=-a_{m+1}(X,V)$ is negative. For $m\le-1$ we have $\chi(X,\tau^m V)=-a_{1-m}(V,X)<0$. Either inequality implies a nonzero extension and excludes compatibility with $X$. Thus only $X,Y$ from these components occur in $G_X$. The sole arc between them goes from $Y$ to $X$ by the $a_0$ column and rigidity. The path displayed above necessarily uses other components. $\square$

## Two Hom comparisons in a common cluster

Work in the hereditary module category over an algebraically closed field. Let $X,Y$ be distinct compatible regular variables, represented by modules. Assume $\operatorname{Hom}(Y,X)=0$. Consider a variable $M$ giving a path $X\to M\to Y$ with $X,M,Y$ together in a cluster. Thus there are nonzero maps $Y\to M$ and $M\to X$.

**Proposition.** Such an $M$ exists precisely when $\operatorname{Hom}(X,Y)=0$ and there is an exceptional object $K$ in

$$\mathcal H={}^\perp X\cap Y^\perp$$

satisfying

$$\chi(X,K)=-b<0,\qquad \chi(K,Y)=-a<0.$$

Here perpendicularity requires vanishing of both Hom and $\operatorname{Ext}^1$ in the indicated direction. When $X,Y$ are Hom-orthogonal, $\mathcal H$ is a hereditary category of rank $n-2$. The correspondence gives $[M]=a[Y]+[K]+b[X]$.

**Proof.** The summands of a rigid module have acyclic endomorphism quiver. Thus the two maps force $\operatorname{Hom}(X,Y)=0$, and $(Y,M,X)$ is an exceptional sequence. We use mutation of exceptional sequences. For an exceptional pair $(L,N)$ every nonzero map $L\to N$ is injective or surjective by Happel–Ringel. Either case implies $\operatorname{Ext}^1(L,N)=0$ by applying $\operatorname{Hom}(-,N)$ to an injection or $\operatorname{Hom}(L,-)$ to a surjection and using heredity. In particular a negative forward Euler value gives zero Hom. We use also the mono-or-epi statement for the evaluation map of an exceptional pair and its dual. [Hubery–Krause, exceptional sequences and braid group action](../papers/hubery-krause-1310.1907/main.tex#L828)

Write $a=\dim\operatorname{Hom}(Y,M)$ and $b=\dim\operatorname{Hom}(M,X)$. The evaluation $Y^a\to M$ is injective, since a surjection would kill every map $M\to X$ by $\operatorname{Hom}(Y,X)=0$. Dually the coevaluation $M\to X^b$ is surjective. Their composite vanishes. Set

$$N=M/Y^a,\qquad K=\ker(N\twoheadrightarrow X^b).$$

Left mutation of $(Y,M)$ gives $(N,Y)$, so $(N,Y,X)$ is exceptional. Orthogonality allows the swap to $(N,X,Y)$. The maps $N\to X$ identify with the maps $M\to X$, so the induced epimorphism $N\to X^b$ is the coevaluation. Right mutation gives $(X,K,Y)$. In particular $K$ is exceptional in $\mathcal H$. Pairing $[K]=[M]-a[Y]-b[X]$ on the left with $X$ and on the right with $Y$ gives the claimed negative values. The category $\mathcal H$ is obtained by first taking $Y^\perp$, then taking the left perpendicular to $X$ inside that hereditary category. Each step lowers the rank by one. [Hubery, perpendicular categories](../papers/hubery-cluster-complex-0812.1475/main.tex#L412)

Conversely $(X,K,Y)$ is exceptional. Its adjacent forward Hom spaces vanish by the negative Euler values. Left mutation of $(X,K)$ gives $(N,X)$ by the universal extension

$$0\to K\to N\to X^b\to0.$$

Then $(N,X,Y)$ is exceptional. Swap $X,Y$ and use $\chi(N,Y)=-a$ to right mutate $(N,Y)$ by the universal extension

$$0\to Y^a\to M\to N\to0.$$

This gives the exceptional sequence $(Y,M,X)$. The displayed sequences give nonzero maps $Y\to M$ and $M\to X$. The forward Ext groups vanish by the exceptional-pair observation and the given compatibility of $X,Y$. The three modules therefore form a rigid sum and extend to a cluster. The nonzero maps also force $M$ to be regular by the separation of preprojective, regular and preinjective modules. The Euler form gives the two Hom dimensions $a,b$. $\square$

For instance take the two acyclic roots below. In each line the columns are written as five-tuples in numerical order. The initial word starts from that acyclic root, followed by the indicated two requests that introduce $M$ at the second requested label.

| Acyclic arrows with multiplicities | Initial word | Requests | $X,Y$ labels | $K$ | $M$ | $(a,b)$ |
|---|---|---|---|---|---|---|
| $01(2),02(3),03(2),04(3),21(2),41(1),43(2)$ | $(4,3,1)$ | $(2,4)$ | $3,1$ | $(0,1,2,0,0)$ | $(0,4,2,2,7)$ | $(3,2)$ |
| $01(3),02(2),03(2),04(3),12(2),31(2),32(3),41(1)$ | $(4,3)$ | $(2,0)$ | $3,4$ | $(1,0,8,2,0)$ | $(1,0,8,24,3)$ | $(3,22)$ |

The first row uses $[X]=e_3+2e_4$ and $[Y]=e_1+e_4$. In the second row $[X]=e_3$ and $[Y]=e_4$. All three variable vectors in each row can be checked using $-E^{-T}C_t^{-T}$ after the requests. In the basis $([X],[K],[Y])$ the Euler matrix on these classes is

$$\begin{pmatrix}1&-b&0\\0&1&-a\\0&0&1\end{pmatrix}.$$

### Binary certificates for exceptional vectors and rigid sums

**Theorem.** Let $E=I-N$ be the Euler matrix of an acyclic quiver on $d\ge1$ vertices over an algebraically closed field. The arrow multiplicities and all dimension vectors are given in binary. The following decision problems belong to $\mathrm{NP}$.

* Given a nonnegative integral column $k$, is it the dimension vector of an exceptional module?
* Given a list $k_1,\ldots,k_s$ of nonnegative integral columns, are there exceptional modules $K_j$ of the indicated dimensions such that $\bigoplus_j K_j$ is rigid?

The first question is the case $s=1$. A zero column fails and the empty list passes. Repetitions can be discarded, since a subfamily of a rigid sum is rigid and repeated copies preserve rigidity. If only the **total** dimension vector of a putative rigid module is given, existence of such a module also belongs to $\mathrm{NP}$.

**Certificate and verifier.** Put $t=\sum_{ij}N_{ij}$ and let $h$ be the sum of the $\ell^1$ norms of the distinct requested columns. Use the bound

$$B=h+d(1+t)^d(1+th^2).$$

The certificate is an ordered $d\times d$ matrix $L$ of nonnegative integers containing each requested vector as a column. Require all column sums to be at most $B$. Compute $V=L^TEL$ and require it to be upper unitriangular with nonnegative entries. Run the integer descent above with form $V$ and row $w=\mathbf 1^TL$. Reject a failed trial. For the returned matrix $P$ require $LP$ to be a permutation matrix. These checks use polynomial bit time, including on proposed matrices that fail. Indeed $\log(1+B)=O(\log(d+1)+d\log(1+t)+\log(1+h))$, and the sweep count and multiplier bounds above apply to arbitrary trials. [Integer descent and endpoint test](#computing-the-hereditary-presentation-from-the-input)

**Soundness.** At acceptance the final list consists of the simples in an exceptional order, since $P^TVP=(LP)^TE(LP)$ is upper unitriangular. Reverse the exchanges in the descent. Each is an adjacent left or right mutation on classes up to signs. For an exceptional pair with classes $u,v$ in order, the two choices replace the pair by $(v,u-\chi(u,v)v)$ or $(v-\chi(u,v)u,u)$ up to signs. They are inverse operations up to signs. A zero contact permits a swap and the division rule expands into signed exchanges, as proved above. Thus reversal starting at the simples proves inductively that the columns of $L$ up to signs form an exceptional sequence. Nonnegativity fixes them as dimension vectors. This uses the expansion only to prove existence. The verifier performs each division in one arithmetic update. [Exceptional-pair mutations](../papers/hubery-krause-1310.1907/main.tex#L826)

For any forward pair $A,C$ of this sequence, $\operatorname{Ext}^1(C,A)=0$. If there is a nonzero map $A\to C$, it is mono or epi by Happel–Ringel. In the mono case $\operatorname{Ext}^1(A,C)$ is a quotient of $\operatorname{Ext}^1(C,C)$, and in the epi case it is a quotient of $\operatorname{Ext}^1(A,A)$, by heredity. If the Hom space is zero, the nonnegative Euler value forces the same vanishing. Consequently all the columns together give a rigid sum. [Happel–Ringel](../papers/hubery-cluster-complex-0812.1475/main.tex#L198)

**Completeness and size.** Take the rigid sum $T$ for the distinct requested columns and let $\Lambda=\bigoplus_i P_i$ be the projective generator. Its total dimension $D$ counts all directed paths, including the trivial ones, so $D\le d(1+t)^d$. For each summand $K_j$ take $e_j=\dim\operatorname{Ext}^1(K_j,\Lambda)$. The arrow-space formula for extensions gives $e_j\le t\|k_j\|_1D$. Choose an extension

$$0\longrightarrow\Lambda\longrightarrow M\longrightarrow\bigoplus_j K_j^{e_j}\longrightarrow0$$

whose pullbacks along the individual inclusions are bases of the respective extension spaces. The connecting maps from $\operatorname{Hom}(K_j,\bigoplus_i K_i^{e_i})$ are surjective, so $\operatorname{Ext}^1(T,M)=0$ by rigidity. Applying $\operatorname{Hom}(-,T\oplus M)$ now gives $\operatorname{Ext}^1(M,T\oplus M)=0$ by projectivity of $\Lambda$. The sequence gives a tilting completion, and

$$\|\dim M\|_1\le D+tD\sum_j\|k_j\|_1^2\le D(1+th^2).$$

The basic summands of $T\oplus M$ form a basis of $d$ exceptional modules. Their endomorphism quiver is acyclic, so they admit an order with all nonzero maps between distinct terms going forward. Their dimension columns then give $L$ with the required bound and Euler matrix. In this realization $wL^{-1}=\mathbf 1^T$ is strictly positive. The positive-height descent therefore succeeds, and its endpoint lemma gives the required permutation. [Bongartz completion and the tilting basis theorem](../papers/hubery-cluster-complex-0812.1475/main.tex#L245)

For the total-vector version, guess at most $d$ distinct columns and their positive binary multiplicities, check that their weighted sum equals the input, and apply the same verifier. Any rigid module has such a decomposition by the completion theorem. Each multiplicity and the sum of the distinct column norms are bounded by the total dimension. The zero module uses the empty list. $\square$

**Application to the two strict signs.** Given $k$ in the computed simple basis of $\mathcal H$, check both linear inequalities and use the certificate above with its hereditary Euler matrix. This has polynomial cost in the original input length **and the bit length of $k$**. To infer NP membership of the existential two-sign test from this argument requires a polynomial bit bound for some feasible exceptional $k$ on every positive instance. Deterministic polynomial decision additionally requires a way of finding a witness or deciding feasibility directly.

### Testing supports of size at most two

Fix the simple basis of the two-sided perpendicular constructed below. There is a polynomial bit algorithm for deciding whether the preceding proposition has a solution $K$ supported on at most two of those simples. This gives a sufficient test for a fixed-$X$ stall, including when preceded by a chain of compatible maps in the initial cluster. The support restriction matters already at ambient rank five. [Algorithm](checks/p11_support.py) · [Checks](checks/p11_support_check.py)

**Choice of basis.** Take $W$ in the role of $Y$ in the two-comparison proposition. Thus $W$ is a regular summand of the initial cluster, Hom-orthogonal to $X$. First compute $\mathcal A={}^\perp X$ as above. In its signed exceptional sequence the term at $w$ still has class $[W]$ because $\chi(W,X)=0$. Move it to the end by left mutation. The remaining columns in their old relative order are

$$v_j-\chi_{\mathcal A}(W,v_j)[W]\qquad(j\ne w),$$

where $v_j$ are the signed projected classes. Terms already before $W$ have zero correction. These columns up to signs are a complete exceptional sequence in $\mathcal H={}^\perp X\cap W^\perp$. Apply the positive integer descent with height the dimension sum in $\mathcal A$. Exact inclusion makes the height positive on the desired simples. The proof and polynomial bounds in the presentation algorithm apply again. Write $S$ for the resulting matrix of columns in $\mathcal A$, $E_0$ for the latter's Euler matrix, and set

$$E_1=S^T E_0 S,\qquad F=fS,\qquad G=(S^TE_0[W])^T.$$

The desired conditions on a dimension column $k$ are $Fk<0$ and $Gk<0$. When they hold the negative target in $\mathcal A$ is $[Z]=Sk+a[W]$ with $a=-Gk$. In fact $Z$ is the universal extension of $K$ by $W^a$ in the exceptional pair $(K,W)$. It gives the step $W\to Z$, with $f(Z)=Fk<0$.

**Two vertices.** Test every unit vector first. Extension by zero from an induced subquiver preserves Hom and the Euler form, hence also Ext dimensions. For two distinct vertices with $m$ arrows between them we can therefore work entirely on that pair. If $m=0$ only simples are exceptional. For $m=1$ the only additional possibility is $(1,1)$. For $m\ge2$ define

$$u_0=0,\quad u_1=1,\quad u_{r+1}=m u_r-u_{r-1}.$$

The exceptional classes supported on both vertices are precisely $(u_r,u_{r+1})$ and the reversed pairs for $r\ge1$. Indeed the Euler norm condition for $0<x\le y$ is $x^2+y^2-mxy=1$. For $m=1$ this gives $x=y=1$. For $m\ge2$ we have $0\le mx-y=(x^2-1)/y<x$, so descent gives the list. To realize the list, given $m$ maps $V\to U$ of dimensions $y\to x$ with scalar endomorphisms and $y>0$, the combined map $V^m\to U$ is onto since a complementary subspace of the image would split off at the sink. Its kernel with the $m$ projections to $V$ has dimensions $(my-x,y)$ and the same endomorphism algebra. An endomorphism of $V$ acts on $V^m$, and preserving the kernel is exactly the condition for descending to $U$. This starts with $(y,x)=(1,0)$ and preserves Euler norm one. Duality gives the other ordering. The Euler formula proves rigidity.

For a given ordering write $(a,b)$ for each of the two restricted rows. For $m=2$ test $(a+b)r+b<0$ for both rows. It suffices to try the first integer $r\ge1$ satisfying all the decreasing inequalities, since the other rows are nondecreasing. For $m\ge3$ put $\lambda=(m+\sqrt{m^2-4})/2>2$. Then

$$(\lambda-\lambda^{-1})(a u_r+b u_{r+1})=\lambda^r(a+b\lambda)-\lambda^{-r}(a+b\lambda^{-1}).$$

A zero row precludes strictness. Otherwise let $C$ be the largest absolute entry of the two rows. Since $\lambda$ is irrational, $(a+b\lambda)(a+b\lambda^{-1})=a^2+mab+b^2$ is a nonzero integer. Hence $|a+b\lambda|\ge1/(2C)$ and $|a+b\lambda^{-1}|\le2C$. Once $2^r>2C$, each row has its eventual sign. Testing through $r=\operatorname{bitlength}(C)+2$ is sufficient, with $O(r\log(m+1))$ bits per term. The whole test is polynomial in the input bit length.

**Initial paths.** From $Y$ follow all nonzero Hom maps between initial regular summands. A path reaching $X$ already forces the comparison. Otherwise every reached summand $W$ has $\operatorname{Hom}(W,X)=0$ and therefore belongs to $\mathcal A$. All such paths are compatible steps there. At each reached $W$ with $f(W)=0$ run the two-vertex test. Adding the resulting $W\to Z$ step proves the fixed-variable comparison by rank reduction. This needs at most $n$ choices of $W$. A failed search leaves longer paths and larger supports open.

For the 100 ordered pairs left open by `fixed_witness` on the two seeded samples, the algorithm certifies all nine cases in the table above. In input 35, pair $(1,4)$, the initial path is $4\to3$ in the direction of maps and the test continues with $K=(0,1,0)$. Pair $(3,1)$ already has the initial path $1\to4\to3$. The other 39 rank-four and 52 rank-five pairs give no certificate and survived the respective searches through lengths six and five. The agreement here is with those finite searches.

**A three-vertex counterexample.** Take the acyclic root with unit arrows $01,02,03,13,14,23$, mutate $1,2$ and fix $X=S_1$, $Y=S_2$. The two simples are regular. For example the Coxeter polynomial is $z^5-3z^4-10z^3-10z^2-3z+1$. For $P=\Phi$ and $P=\Phi^{-1}$, direct multiplication gives $v_j=P^je_i\ge0$ for $0\le j\le4$, $i=1,2$, with $v_4\ge v_3\ge v_0,v_1,v_2$. Thus the recurrence $v_{j+5}=3v_{j+4}+10v_{j+3}+10v_{j+2}+3v_{j+1}-v_j$ preserves nonnegativity. The symmetrized form is indefinite, as its value on the all-ones vector is negative.

Contracting the two simples as in the rank test below gives one arrow $0\to4$ and three arrows $0\to3$. In the order $(0,4,3)$ write $k=(l,u,r)$. The two rows $F=(1,-1,-1)$ and $G=(-1,0,1)$ require

$$r<l<u+r.$$

These force $l,u>0$. Setting $r=0$ would require $u>l>0$ on the single arrow, impossible for an exceptional object. At $(3,3,1)$ use the identity on $0\to4$ and the three coordinate projections on $0\to3$. The endomorphisms are scalar and the Euler norm is one. Thus three vertices are necessary and sufficient in this basis. The computed presentation returns exactly the same $E_1,F,G$. The two initial classes with $p_1>p_2$ both stall on $(4,0,3)$, which is shortest. [Direct enumeration](checks/p11_three_vertex_check.py)

### Schofield decompositions of a smallest solution

Use the two-sided perpendicular $\mathcal H={}^\perp X\cap Y^\perp$ of the two-comparison proposition and put $F(W)=\chi(X,W)$ and $G(W)=\chi(W,Y)$. Suppose there is an exceptional $K$ with $F(K),G(K)<0$. Choose one of least total dimension in the simple basis of $\mathcal H$.

**Proposition.** If $K$ is nonsimple, take any Schofield sequence in $\mathcal H$

$$0\longrightarrow V^b\longrightarrow K\longrightarrow U^a\longrightarrow0$$

with $(U,V)$ an orthogonal exceptional pair, $a,b>0$, and $m=\dim\operatorname{Ext}^1(U,V)>0$. Such a sequence exists by [Schofield induction](../papers/hubery-krause-1310.1907/main.tex#L1473). Exactly one of the following sign patterns holds, with $u,v>0$ and $p,q\ge0$.

| Pattern | $(F(U),G(U))$ | $(F(V),G(V))$ |
|---|---|---|
| 1 | $(p,-u)$ | $(-v,q)$ |
| 2 | $(-u,0)$ | $(0,-v)$ |

In pattern 1 with $pq>0$, either $U$ is injective in $\mathcal H$ or $V$ is projective there. In all other cases $(a,b)$ is $(1,m)$ or $(m,1)$. In every case

$$\max(a,b)\le 2m^2 C,\qquad C=\max\{|F(U)|,|G(U)|,|F(V)|,|G(V)|\}.$$

**Proof.** Negative Euler values give $\operatorname{Hom}(X,K)=\operatorname{Hom}(K,Y)=0$. The subobject and quotient therefore give $F(V)\le0$ and $G(U)\le0$. By minimality neither $U$ nor $V$ has two negative values. If $F(V)<0$ then $G(V)\ge0$, forcing $G(U)<0$ and $F(U)\ge0$. If $F(V)=0$ then $F(U)<0$, whence $G(U)=0$ and $G(V)<0$. This proves the table. Orthogonality and the Euler norm give

$$a^2+b^2-mab=1.$$

Consider pattern 1 with $p,q>0$. The strict tests read $bv>ap$ and $au>bq$. The evaluation $X^p\to U$ and coevaluation $V\to Y^q$ are each mono or epi by the exceptional-pair rule. An epimorphism $X^p\twoheadrightarrow U$ implies injectivity of $U$ in $\mathcal H$, since for every $D\in\mathcal H$ the space $\operatorname{Ext}^1(D,U)$ is a quotient of $\operatorname{Ext}^1(D,X^p)=0$. Dually a monomorphism $V\hookrightarrow Y^q$ implies projectivity of $V$ there. Here extensions in $\mathcal H$ agree with ambient extensions by extension closure.

Suppose instead that the first map is monic and the second epic. Pullback and pushout give a joint surjection

$$\operatorname{Ext}^1(U,V)\longrightarrow
\operatorname{Ext}^1(X^p,V)\oplus\operatorname{Ext}^1(U,Y^q).$$

Indeed prescribe the second component first by heredity. Write $J=\ker(V\to Y^q)$. To correct the first component, lift the desired difference to $\operatorname{Ext}^1(X^p,J)$ using $\operatorname{Ext}^1(X^p,Y^q)=0$. Lift again to $\operatorname{Ext}^1(U,J)$ by heredity and push out along $J\to V$. This correction has second component zero. Consequently

$$m\ge pv+qu>p^2a/b+q^2b/a\ge a/b+b/a=m+1/(ab),$$

which is impossible.

For the multiplicity claims, the exact extension-closed category generated by $U,V$ is the hereditary category on two simples with $m$ arrows from $U$ to $V$. Indeed the pair is Hom-orthogonal and exceptional, hence gives its simple objects, with the extension groups inherited from $\mathcal H$. [Hereditary subcategories](../papers/hubery-krause-1310.1907/main.tex#L1397) The two-vertex calculation above applies to $a,b$ in this category. For $m=1$ the norm equation gives $(1,1)$. For $m\ge2$, the two first pairs $(1,m),(m,1)$ each occur, and every later pair in either sequence has both entries at least $m$ with at least one strictly larger. All the ratios $b/a$ lie in $[1/m,m]$. Pattern 2 admits both first pairs. In pattern 1 with $q=0$, the condition $b/a>p/v$ permits $(1,m)$ whenever it permits any pair. With $p=0$ the dual argument permits $(m,1)$. Each later pair would give strictly greater total dimension than an available first pair.

Finally let $pq>0$. On the branch $(u_r,u_{r+1})$ or its reversal, the chosen index $r$ must be the first feasible one by minimality. For $m=2$ the two linear tests give $r\le C+1$. For $m\ge3$ put $\lambda=(m+\sqrt{m^2-4})/2$. The norm calculation in the two-vertex test gives the eventual signs as soon as $\lambda^j>2C$. If $r\ge2$ then $\lambda^{r-1}\le2C$, since otherwise $r-1$ would already work. Thus $u_{r-1}\le2C$ and $u_{r+1}\le m^2u_{r-1}$. The first pair also satisfies the claimed bound. $\square$

In the case $pq>0$ the bounded factor lies among the columns of $E_1^{-1}$ for injectives or among its rows for projectives, where $E_1$ is the hereditary Euler matrix of $\mathcal H$. The multiplicity bound depends on the dimensions of both factors through $m$ and $C$.

### A simultaneous bit bound in pattern 1

**Theorem.** Suppose every Schofield sequence of the chosen minimum $K$ has pattern 1. The numbers $p,q$ in the table may vanish independently, with different choices in different sequences. Let $E$ be the Euler matrix of the full subquiver on the support of $k=[K]$ in $\mathcal H$. Restrict the rows $F,G$ to that support and let $d$ be its size. Use the maximum absolute row sum norm for matrices and the maximum absolute coordinate for vectors. Put

$$N=\max(\|E^{-1}\|_\infty,\|E^{-T}\|_\infty),\qquad
H=2N\max(1,\|F\|_\infty,\|G\|_\infty),\qquad
D=H^2\sum_{ij}|E_{ij}|.$$

Then

$$\boxed{\|k\|_\infty\le H(1+D)^{d-1}.}$$

One can compute a uniform upper bound before knowing the support by using the full data of $\mathcal H$ in these formulas. Indeed inverse Euler entries count directed paths and can only decrease on restriction. With $t$ arrows counted with multiplicities, $N\le d(1+t)^d$ and $\sum|E_{ij}|=d+t$. The displayed bound therefore has polynomial bit length.

**Duality.** Write $A=-F(k)$ and $B=-G(k)$. We may assume $A\ge B$ by passing if necessary to the opposite category, with endpoints $(Y^*,X^*)$ and solution $K^*$. Vector-space duality transposes $E$, exchanges $F,G$ and exchanges the roles of $(U,V)$ and $(V^*,U^*)$ with multiplicities $(b,a)$. It preserves total dimension, minimality and each of patterns 1 and 2. In pattern 1 it interchanges $p,q$ and $u,v$. The bound is invariant under this operation. In particular the inequality $A\ge B$ is a choice of orientation.

**Simultaneous bases.** Work inside the support, so $K$ is sincere. The category on the support is full and extension closed, and every Schofield sequence for $K$ lies there. Use $B_i$ for the indecomposable summands of the basic Bongartz complement of $K$, with each isomorphism class taken once. They correspond bijectively to the $d-1$ Schofield sequences. In this correspondence $(B_i,K)$ is an exceptional pair in the rank-two category generated by $(U_i,V_i)$. We use here the proof of Schofield's theorem by Ringel, including the fact that a sincere exceptional module is faithful and the characterization of the complement by cogeneration. [Ringel, *Exceptional objects in hereditary categories*, §§2–3, Theorem 3.1 and Lemmas 3.2–3.4](https://www.math.uni-bielefeld.de/~ringel/opus/exc-obj.pdf)

Suppress $i$ on $a,b,m,U,V$ in the formulas for one pair. In the ordered simple basis $U,V$ the Euler matrix is $\left(\begin{smallmatrix}1&-m\\0&1\end{smallmatrix}\right)$. Orthogonality $\chi(K,B_i)=0$, nonnegativity and Euler norm one give

$$[B_i]=(ma-b)[U]+a[V],\qquad \chi(B_i,K)=m.$$

Indeed $(ma-b,a)$ spans the kernel of $(a,b-am)$ and has norm one by $a^2+b^2-mab=1$. The coevaluation embeds $B_i$ in $K^m$ since $B_i$ is cogenerated by $K$. Its cokernels $C_i$ are exactly the indecomposable summands of the dual Bongartz complement. They are the indecomposable injectives in ${}^\perp K$ inside the support. This uses the Bongartz bijection in the sincere case and the dual of the projective generator theorem, where the approximation from copies of $K$ to $B_i$ is zero and dually $\operatorname{Hom}(C_i,K)=0$. [Hubery, Bongartz bijection](../papers/hubery-cluster-complex-0812.1475/main.tex#L350) · [Perpendicular generators](../papers/hubery-cluster-complex-0812.1475/main.tex#L412)

Thus $[C_i]=m k-[B_i]=b[U]+(mb-a)[V]$. Write $T_i$ for the dimension column in support coordinates of the simple of ${}^\perp K$ with injective envelope $C_i$. We have $T_i\ge0$, $\chi(T_i,C_j)=\delta_{ij}$ and $\chi(T_i,K)=0$. The columns $k,[C_1],\ldots,[C_{d-1}]$ form a tilting basis. For every row $h$ we obtain

$$E^{-T}h^T=h(k)k-\sum_i h(B_i)T_i. \tag{S}$$

Pairing either side on the right with $K$ gives $h(k)$, and pairing with $C_j$ gives $m_jh(k)-h(B_j)=h(C_j)$ since $\chi(K,C_j)=m_j$.

**A positive combination.** Set

$$\Delta_i=A G(B_i)-B F(B_i)=B F(C_i)-A G(C_i).$$

In pattern 1, $\Delta_i=uv-pq>0$. The identity follows by the rank-two formulas and the norm equation. Positivity follows from $bv>ap$ and $au>bq$. We claim the stronger bound $\Delta_i\ge A$ whenever $G(B_i)\ne0$.

Indeed $F(B_i)\le0$ and $G(C_i)\le0$ by the embedding and quotient of copies of $K$. For $G(B_i)>0$ the first expression for $\Delta_i$ proves the claim. Suppose $G(B_i)<0$. If $a\le b$, then $ma-b=(a^2-1)/b<a$ and $[B_i]$ is strictly smaller in total dimension than $k$. Also

$$F(B_i)=(ma-b)p-av<0$$

since $ma-b<a^2/b$ and $bv>ap$. This contradicts minimality. Hence $a>b$. Now $mb-a=(b^2-1)/a<b$ and $[C_i]$ is strictly smaller than $k$. We have $G(C_i)=-bu+(mb-a)q<0$ by $au>bq$, so minimality forces $F(C_i)\ge0$. The second expression for $\Delta_i$ proves the claim by integrality.

Apply (S) to $BF-AG$ to obtain

$$E^{-T}(BF-AG)^T=\sum_i\Delta_iT_i.$$

The left side has maximum norm at most $AH$. Every summand on the right is nonnegative. Thus $\|T_i\|_\infty\le H$ for every $i$ in $I=\{i:G(B_i)\ne0\}$. Only these simple columns enter the second application of (S),

$$z=-E^{-T}G^T=B k+\sum_{i\in I}G(B_i)T_i,\qquad \|z\|_\infty\le H/2.$$

**Recovering the coefficients.** Pair on the left with $T_j$, $j\in I$. This removes $k$ and gives the system

$$\sum_{i\in I}\chi(T_j,T_i)G(B_i)=\chi(T_j,z).$$

The coefficient matrix is a principal submatrix of a hereditary simple Euler matrix and hence upper unitriangular after topological ordering. Its entries and those of the right side have absolute value at most $D$. During back substitution each new absolute coefficient is at most $D$ times one plus the sum of the absolute coefficients found so far. It follows that $1+\sum_{i\in I}|G(B_i)|\le(1+D)^{|I|}$. Substitution into the formula for $z$ and $B\ge1$ prove the bound, also for $I=\varnothing$. $\square$

### The simultaneous bound on the pendant diamond

In the three-vertex contraction above, vary the number of direct arrows $0\to3$ in the original diamond to $m-2$ for $m\ge3$. In the contracted basis $(0,4,3)$ we have

$$E=\begin{pmatrix}1&-1&-m\\0&1&0\\0&0&1\end{pmatrix},\qquad
F=(1,-1,-1),\qquad G=(-1,0,1).$$

Every exceptional solution $(l,u,r)$ satisfies $r<l<u+r$. Indecomposability requires $u\le l$, since a complement to the image at the single-arrow sink splits off. Hence $r\ge1$, and

$$1=l^2+r^2-mlr+u(u-l)\le l^2+r^2-mlr.$$

This forces $l>(m-1)r$, since $l\le(m-1)r$ would bound the right side by $r^2-lr<0$. Thus $l\ge m$ and $u>l-r>(m-2)r$ gives $u\ge m-1$. More precisely, $u\ge l-r+1\ge(m-2)r+2\ge m$. The vector $k=(m,m,1)$ attains the coordinatewise lower bounds. Take the identity on the single arrow and the $m$ coordinate functionals on the other arrows. The endomorphisms are scalar and the Euler norm is one.

Taking the entire space at either sink as a submodule gives two Schofield sequences. The quotients are respectively $m$ copies of the identity on a single arrow and the representation by the $m$ coordinate functionals. The factors in each pair have disjoint supports, are exceptional and have the indicated extension dimension. These are all the sequences by the support count.

| $i$ | $[U_i]$ | $[V_i]$ | $(a_i,b_i,m_i)$ | $[B_i]$ | $[C_i]$ | $T_i$ | $\Delta_i$ |
|---|---|---|---|---|---|---|---|
| 1 | $(1,1,0)$ | $(0,0,1)$ | $(m,1,m)$ | $(m^2-1,m^2-1,m)$ | $(1,1,0)$ | $(1,1,0)$ | $1$ |
| 2 | $(m,0,1)$ | $(0,1,0)$ | $(1,m,m)$ | $(0,1,0)$ | $(m^2,m^2-1,m)$ | $(1,0,m)$ | $m-1$ |

Both sequences have pattern 1. Originally $(A,B)=(1,m-1)$. In the opposite category the $B_i,C_i$ swap and the determinants stay fixed. The new $T_i$ are $(m^2-1,0,m)$ and $(0,1,0)$. Only the second enters the reconstruction. Its coefficient is $1-m$ and $z=(m,1,1)$, giving $k=z-(1-m)(0,1,0)$. Here $H=2(m+2)$ and $D=H^2(m+4)$. At $m=3$ the two determinants are $1,2$ and the bound is $3\le 4\,914\,010$.

The checker computes the $T_i^T$ as the last two rows of $(E[k\ C_1\ C_2])^{-1}$. The first row is $(k-\sum_i m_iT_i)^T$. It checks (S) on a basis in both orientations and solves the restricted system for $m=3,4,5,10,64,1024,2^{100}$. [Exact instance check](checks/p11_schofield_check.py)

### A simultaneous bit bound in pattern 2

**Theorem.** Suppose every Schofield sequence of the chosen minimum has pattern 2. With the support and constants of the pattern-1 theorem,

$$\|k\|_\infty\le d H(1+D)^{d-1}.$$

**Proof.** Again choose $A\ge B$ by duality. Use the simples $S_i$ of $K^\perp$ dual to its projective generators $B_i$, so $\chi(B_j,S_i)=\delta_{ji}$ and $\chi(k,S_i)=0$. In support coordinates, the dual of (S) is

$$E^{-1}h^T=h(k)k-\sum_i h(C_i)S_i.\tag{S'}$$

Indeed pairing on the left with $k$ and with each $B_j$ gives $h(k)$ and $m_j h(k)-h(C_j)=h(B_j)$ respectively. In pattern 2 we have $A=a_i u_i$, $B=b_i v_i$, $F(C_i)=-b_i u_i$ and $\Delta_i=-u_i v_i$. Substitution in (S') gives

$$E^{-1}(BF-AG)^T=\sum_i\frac{AB}{a_i b_i} S_i,\qquad
k=-\frac{E^{-1}F^T}{A}+\sum_i\frac{b_i}{a_i}S_i.$$

The first identity bounds each $\|S_i\|_\infty$ by $H a_i b_i/B$ since the columns are nonnegative and the left side has maximum norm at most $AH$. When $b_i=1$ the contribution $(b_i/a_i)S_i$ to the second identity consequently has norm at most $H/B$. Otherwise $a_i=1$ by the multiplicity result, and $b_i\le B$, so $\|S_i\|_\infty\le H$.

Let $I=\{i:b_i>1\}$ and write $k=z+\sum_{i\in I}b_i S_i$. The preceding estimates give $\|z\|_\infty\le H/(2A)+(d-1)H/B\le dH$. Pairing on the right with $S_j$ for $j\in I$ gives

$$\sum_{i\in I} b_i\chi(S_i,S_j)=-\chi(z,S_j).$$

The matrix is unitriangular in a topological order, with entries bounded in absolute value by $D$. The right side is bounded by $dD$. At each substitution $d$ plus the sum of the absolute coefficients found so far increases by a factor at most $1+D$. Thus $d+\sum_{i\in I}b_i\le d(1+D)^{|I|}$. Substitution gives the result. $\square$

**Example exercising both branches.** Take the path $0\to1\to2\to3\to4\to5$ with successive multiplicities $1,m,m,1,1$ for $m\ge2$, and three additional arrows $0\to5$. The triple arrow gives wild type. Mutate at the two nonadjacent interior vertices $1,4$ to obtain the compatible simples $X=S_1$, $Y=S_4$.

To check regularity, denote the path weights by $w_j$ on $j\to j+1$ and write $y=\Phi x$ for the ambient Coxeter operation. For $x\ge0$ with $x_0\ge x_5$ the Euler equations give $y_5=3x_0+w_4x_4-x_5\ge w_4x_4$. Descending from $j=4$ to $1$ gives

$$y_j=w_{j-1}x_{j-1}+w_j y_{j+1}-x_j\ge w_{j-1}x_{j-1}.$$

Thus $y_0=w_0y_1+3y_5-x_0\ge y_5$. This argument uses only $w_j\ge1$, so the reversed path gives the inverse invariant cone $x\ge0$, $x_5\ge x_0$. All translates of the two interior unit vectors are nonnegative, proving regularity.

In the contraction for $\mathcal H$, the maps on $0\to1$ and $4\to5$ are invertible. On vertices $(0,2,3,5)$ the two signs require $m k_2>k_0$ and $k_3>k_5$. In particular $a=k_2$ and $b=k_3$ are positive. Restriction of a rigid representation to the edge $2\to3$ is rigid by projection of the change-of-basis differential, so $a^2+b^2-mab\ge1$. If $1\le a\le b\le m-1$, then $a^2+b^2-mab\le a^2-ab\le0$. Interchanging the entries proves $a+b\ge m+1$ in all cases. Both $(1,m)$ and $(m,1)$ extended by zero attain the minimum by the two-vertex calculation.

On their support $F=(-m,0)$ and $G=(0,-1)$. The unique sequence has $U=S_2$, $V=S_3$, $A=ma\ge B=b$, and $\Delta=-m$. Its column $S_1$ in (S') is $(ma-b,a)^T$. For $(a,b)=(1,m)$ this is $(0,1)^T$ and the restricted system recovers $b=m$. For $(a,b)=(m,1)$ the column $(m^2-1,m)^T$ enters with coefficient $1/m$. The checker verifies both reconstructions at $m=2,3,10,2^{100}$. [Exact instance check](checks/p11_schofield_check.py)

### Order and duality for mixed Schofield sequences

Use the same full subquiver on the support of $K$ as in the simultaneous bounds, with Euler matrix $E$, pairing $\chi$ and Coxeter operation $\Phi=-E^{-1}E^T$. All perpendiculars to $K$ in this subsection are taken inside this support. Pairings with $X,Y$ and the corresponding Hom and extension spaces are in the original ambient category. Both inclusions are full, exact and extension closed.

Index the vertices of the hereditary quiver of $K^\perp$ by its projectives $B_i$, with simple tops $S_i$. Use $C_i$ and $T_i$ for the paired injectives and their simple socles in ${}^\perp K$. The two quivers agree with this indexing. Indeed $[C_i]=m_i k-[B_i]$ gives

$$\chi(C_i,C_j)=\chi(B_i,B_j).$$

Both sides count the paths from $j$ to $i$ in their respective quivers, by the injective and projective formulas for Hom. The path counts determine the arrow counts by inversion of the simple Euler matrix. In particular an arrow $i\to j$ gives a monomorphism $B_j\hookrightarrow B_i$ and an epimorphism $C_j\twoheadrightarrow C_i$.

**Convexity.** The set $P=\{i:G(B_i)<0\}$ is predecessor closed and $Q=\{i:F(C_i)<0\}$ is successor closed. The pattern-2 indices are exactly $P\cap Q$, so every directed path between them stays in that set.

**Proof.** The pairs $(B_i,Y)$ and $(X,C_i)$ are exceptional by the definition of $\mathcal H$. Thus their forward Euler values are negative exactly when the forward extension spaces are nonzero. Here we use the exceptional-pair Hom and extension dichotomy proved above. For $i\to j$, heredity gives surjections

$$\operatorname{Ext}^1(B_i,Y)\twoheadrightarrow\operatorname{Ext}^1(B_j,Y),\qquad
\operatorname{Ext}^1(X,C_j)\twoheadrightarrow\operatorname{Ext}^1(X,C_i).$$

These give the two closure assertions. Pattern 2 has $G(B_i)=-a_i v_i<0$ and $F(C_i)=-b_i u_i<0$. For each pattern-1 index, the smaller-summand argument in the proof of the pattern-1 bound gives $G(B_i)<0\Rightarrow F(C_i)\ge0$. That argument uses minimality and just the one sequence. This proves the claim. $\square$

**Tilting bases.** For every predecessor-closed set $I$ the following objects form a tilting basis in the support category,

$$\mathcal B(I)=\{C_i:i\in I\}\cup\{K\}\cup\{B_j:j\notin I\}.$$

Let $D(I)$ and $D^*(I)$ be the two classes Euler-dual to the position of $K$, characterized for $W\in\mathcal B(I)$ by

$$\chi(D(I),W)=\chi(W,D^*(I))=\mathbf 1_{W=K}.$$

Both are signed exceptional classes and

$$D(I)=k-\sum_{i\in I}m_iT_i,\qquad
D^*(I)=k-\sum_{j\notin I}m_jS_j=-\Phi D(I).$$

Consequently $D(I)$ decreases coordinatewise under inclusion and $D^*(I)$ increases. When adding only pattern-2 indices, $F(D(I))$ increases weakly and $G(D^*(I))$ decreases weakly.

**Proof.** Take $i\in I,j\notin I$. Apply $\operatorname{Hom}(-,B_j)$ to $0\to B_i\to K^{m_i}\to C_i\to0$. As $B_j\in K^\perp$, this gives $\operatorname{Hom}(C_i,B_j)=0$ and $\operatorname{Ext}^1(C_i,B_j)\cong\operatorname{Hom}(B_i,B_j)=0$, since a path from $j$ to $i$ would put $j$ in $I$. In the other direction $\operatorname{Ext}^1(B_j,C_i)=0$ follows from $\operatorname{Ext}^1(B_j,K)=0$ and heredity. All remaining pairs occur together in a Bongartz or dual Bongartz completion. The classes are a basis by replacing $B_i$ by $m_i k-[B_i]$ for each $i\in I$ in the original tilting basis. Hence the displayed rigid sum is tilting.

The identities $\chi(T_i,B_j)=-\delta_{ij}$ and $\chi(C_j,S_i)=-\delta_{ij}$ follow from the formulas for the $C_j$. Together with $\chi(T_i,K)=\chi(K,S_i)=0$ and $\chi(B_j,K)=\chi(K,C_j)=m_j$, they verify both expansions on every member of $\mathcal B(I)$. The identity $\chi(v,w)=-\chi(w,\Phi v)$ then gives $D^*(I)=-\Phi D(I)$ by uniqueness. To see the signed-root assertion, order the tilting basis as an exceptional sequence and move $K$ to the last position by right mutations. At each step its class changes from $v$ to $v-\chi(v,w)w$ up to sign, where $w$ is the adjacent class on the right. These subtractions make it left orthogonal to all the other classes and preserve the pairing with $K$ on the right, since $\chi(w,K)=0$. The resulting class, up to sign, is $D(I)$. Moving $K$ to the first position by left mutations gives the dual assertion. [Exceptional-pair mutations](../papers/hubery-krause-1310.1907/main.tex#L826)

Finally $S_i,T_i$ are nonnegative. For $i\in P\cap Q$, the exceptional-pair dichotomy gives $\operatorname{Hom}(X,C_i)=0=\operatorname{Hom}(B_i,Y)$. The socle injection $T_i\hookrightarrow C_i$ and the top quotient $B_i\twoheadrightarrow S_i$ imply $\operatorname{Hom}(X,T_i)=0=\operatorname{Hom}(S_i,Y)$. Thus $F(T_i)\le0$ and $G(S_i)\le0$. Adding $i$ changes the indicated pairings by $-m_i F(T_i)\ge0$ and $m_iG(S_i)\le0$. $\square$

### The pattern-2 submodules form a chain

Let $M=P\cap Q$, and for $i\in M$ let $L_i\subset K$ be the submodule $V_i^{b_i}$ of the Schofield sequence. Put $r_i=b_i/a_i$. All dimensions and submodules in this argument are in the category on the support of $K$.

**Proposition.** The $L_i$ are totally ordered by inclusion. Number the indices in order of strictly decreasing submodule size. The induced quiver on $M$ is a directed chain in that order, with $r_i/r_j$ parallel arrows from $j$ to $i$ for each consecutive pair $j,i$. For any earlier $j$ and later $i$, the number of directed paths from $j$ to $i$ is $r_i/r_j$.

**Proof.** Every submodule $L\subseteq K$ satisfies $F(L)\le0$ and $G(L)\ge-B$. Indeed $\operatorname{Hom}(X,L)=0$ and $\operatorname{Hom}(K/L,Y)=0$ by the corresponding vanishings for $K$. Each $L_i$ attains both bounds, since $F(V_i)=G(U_i)=0$. Additivity on the exact sequence of intersection and sum implies that $L_i\cap L_j$ and $L_i+L_j$ attain both bounds too.

Define the column $z(L)$ by $z_h(L)=-\chi(T_h,L)$ for all $d-1$ indices, using both patterns. It is nonnegative since $\operatorname{Hom}(T_h,K)=0$. As a rational linear map on classes, $z$ has kernel $\mathbb Q k$ by $\chi(T_h,C_s)=\delta_{hs}$. The rank-two formulas give

$$[V_i]=b_i k-a_i[C_i],\qquad [U_i]=a_i k-b_i[B_i],\qquad z(L_i)=a_i b_i e_i.$$

In particular the classes of distinct $L_i$ differ. For $L=L_i\cap L_j$, the inequalities $0\le z(L)\le z(L_i)+z(L_j)$ express $z(L)$ as $\lambda z(L_i)+\mu z(L_j)$ with $\lambda,\mu\ge0$. The same equation holds for their classes, since the difference is in $\mathbb Q k$ and $F$ vanishes on all three classes while $F(k)<0$. Applying $G$ now gives $\lambda+\mu=1$. The total dimension of $L$ is at least the smaller of the two total dimensions. Thus the intersection equals the smaller submodule, proving comparability and strictness.

Suppose $L_i\subsetneq L_j$. Every map $V_i\to K$ lands in $L_i$ since $\operatorname{Hom}(V_i,U_i)=0$. Also $\operatorname{Ext}^1(V_i,L_j)=0$ by $V_i\hookrightarrow L_j$, rigidity of $L_j$ and heredity. Applying $\operatorname{Hom}(V_i,-)$ to the sequence for $j$ therefore gives $\operatorname{Hom}(V_i,U_j)=0$. Heredity gives $\operatorname{Ext}^1(V_i,U_j)=0$ as well, first using $V_i\hookrightarrow K$ and then $K\twoheadrightarrow U_j$. Consequently

$$0=\chi(V_i,U_j)=b_i a_j-a_i b_j\chi(B_i,B_j).$$

The path count is thus $\chi(B_i,B_j)=r_i/r_j$. Convexity keeps every such path inside $M$. For consecutive indices each path must be a single arrow. Concatenating these arrows along the chain already accounts for the entire path count between any two indices by telescoping the ratios. This proves the assertion about the induced quiver. $\square$

### Divisibility and signs along the chain

For $L_i\subsetneq L_j$ the preceding proof gives $\chi(V_i,U_j)=0$. Pair the decomposition $k=a_j[U_j]+b_j[V_j]$ on the left with $V_i$, using $\chi(V_i,K)=b_i$. Pair $k=a_i[U_i]+b_i[V_i]$ on the right with $U_j$, using $\chi(K,U_j)=a_j$. This gives

$$\chi(V_i,V_j)=b_i/b_j,\qquad \chi(U_i,U_j)=a_j/a_i.$$

Thus $b_j\mid b_i$ and $a_i\mid a_j$. In chain order the $b_i$ increase and the $a_i$ decrease, both weakly. Each index has $b_i=1$ or $a_i=1$. The former indices form a prefix, the latter a suffix, with overlap exactly at $m_i=1$.

**Arrow bounds.** Our convention for the common perpendicular quiver is

$$n_{ji}=\#\{\text{arrows }j\to i\}=\dim\operatorname{Ext}^1(T_j,T_i)=\dim\operatorname{Ext}^1(S_j,S_i).$$

On the chain an arrow $j\to i$ goes from the earlier, larger $L_j$ to the later, smaller $L_i$. The following inequalities hold on the full index set.

$$\begin{aligned}
 G(T_j)<0<G(T_i)&\quad\Longrightarrow\quad n_{ji}\ge -G(T_j)G(T_i),\\
 F(S_j)>0>F(S_i)&\quad\Longrightarrow\quad n_{ji}\ge -F(S_j)F(S_i).
\end{aligned}$$

**Proof.** For $p=G(T_i)>0$, the exceptional pair $(T_i,Y)$ has coevaluation $T_i\to Y^p$ either monic or epic. An injection would give a surjection $\operatorname{Ext}^1(Y^p,W)\twoheadrightarrow\operatorname{Ext}^1(T_i,W)$ for every $W$ in the support category. The first space vanishes by $W\in Y^\perp$. This would make $T_i$ projective in the support category, contradicting $\operatorname{Hom}(T_i,K)=0$ since $K$ is sincere there. Thus the coevaluation is epic. Heredity gives

$$\operatorname{Ext}^1(T_j,T_i)\twoheadrightarrow\operatorname{Ext}^1(T_j,Y^p).$$

The first space has dimension $n_{ji}$ by extension closure. The second has dimension $-pG(T_j)$ by the exceptional-pair dichotomy. Duality interchanges $T,S$ and $G,F$ and reverses the arrows, giving the second inequality. $\square$

If both signs of $G(T_i)$ occur on $M$, there is precisely one negative and one positive entry, in that order and consecutive. Indeed every negative index has an arrow to every positive index and the induced quiver is a directed chain. The corresponding statement for $F(S_i)$ has the signs in reverse order. Consequently, during the addition of the pattern-2 indices the increments of $G(D(I))$ are either all of one weak sign or zero except for an increase followed by a decrease at two successive indices of $M$. The same alternatives hold for $F(D^*(I))$ since its increments are $m_iF(S_i)$.

### The hereditary path on the successive quotients

Suppose $M$ has $t\ge1$ indices, numbered $1,\ldots,t$ in chain order. Append $L_0=K$ and $L_{t+1}=0$, with $b_0=a_{t+1}=1$ and $b_{t+1}=0$. Put $R_{ij}=L_i/L_j$ for $0\le i<j\le t+1$ and $R_i=R_{i,i+1}$.

**Proposition.** Every $R_{ij}$ is the direct sum of $b_i a_j$ copies of a single exceptional module. Write $R_i=Z_i^{w_i}$ with $w_i=b_i a_{i+1}$. The modules $Z_0,\ldots,Z_t$ are pairwise Hom-orthogonal. They are the simples of a full extension-closed hereditary subcategory on the directed path $0\to1\to\cdots\to t$. Its arrow count from $i-1$ to $i$ is

$$e_i=\frac{a_i}{a_{i+1}}\frac{b_i}{b_{i-1}}.$$

The two functionals restrict to $F(Z_0)=-A/a_1$ and $G(Z_t)=-B/b_t$, with every other value zero. The class of $K$ in this category is $(w_0,\ldots,w_t)^T$.

**Interval pairings.** For $1\le i<j\le t$, the path count in the reverse direction is zero. Expand $[V_i]=b_i k-a_i[C_i]$ and $[V_j]=b_j k-a_j[C_j]$. Since $\chi(C_i,C_j)=0$, we have

$$\chi(V_i,V_j)=b_i(b_j-a_jm_j)=\frac{b_i(1-a_j^2)}{b_j},\qquad
\chi(V_j,V_i)=\frac{b_j}{b_i}.$$

The first equality uses $b_j^2-m_j a_j b_j=1-a_j^2$. Multiplying by $b_i b_j$ and including the end cases gives

$$\chi(L_i,L_j)=b_i^2(1-a_j^2),\qquad \chi(L_j,L_i)=b_j^2\quad(i<j),\qquad \chi(L_i,L_i)=b_i^2.$$

At $i=0$ these follow from $\chi(K,U_j)=a_j$ and $\chi(V_j,K)=b_j$. The convention at $t+1$ gives zero in both directions. Subtracting gives $\chi(R_{ij},R_{ij})=(b_i a_j)^2$.

**Rigidity and multiplicity.** Write $R=R_{ij}$. Since $R\hookrightarrow K/L_j$ and $\operatorname{Hom}(L_j,K/L_j)=0$, we have $\operatorname{Hom}(L_j,R)=0$. The quotient $L_i\twoheadrightarrow R$ and heredity give $\operatorname{Ext}^1(L_i,R)=0$ by rigidity of $L_i$. Applying $\operatorname{Hom}(-,R)$ to $0\to L_j\to L_i\to R\to0$ now gives $\operatorname{Ext}^1(R,R)=0$.

For internal $i<j$, $\dim\operatorname{Hom}(V_j,V_i)=b_j/b_i$ by the pairing and $\operatorname{Ext}^1(V_j,V_i)=0$ from the inclusion in $L_i$. The $b_j$ components of the monomorphism $V_j^{b_j}\to V_i^{b_i}$ form a basis of $\operatorname{Hom}(V_j,V_i^{b_i})$. Indeed they are linearly independent by injectivity and there are $b_i(b_j/b_i)=b_j$ dimensions. A change of basis in the domain therefore presents this map as $b_i$ copies of the evaluation $V_j^{b_j/b_i}\to V_i$. Its cokernel $R$ is a sum of $b_i$ copies.

Dually $R$ is the kernel of $U_j^{a_j}\twoheadrightarrow U_i^{a_i}$. Here $\operatorname{Ext}^1(U_j,U_i)=0$ by the surjection and rigidity of $U_j$, so $\dim\operatorname{Hom}(U_j,U_i)=a_i/a_j$. Changing basis in the codomain gives $a_j$ copies of the coevaluation $U_j\to U_i^{a_i/a_j}$. Thus $R$ is a sum of $a_j$ copies as well. The end cases follow directly from $L_i=V_i^{b_i}$ and $K/L_j=U_j^{a_j}$, with $R_{0,t+1}=K$.

At least one of $b_i,a_j$ equals one, by the prefix and suffix property. Thus $R=W^{b_i a_j}$ for a rigid module $W$. Its Euler norm is one by the interval pairing, so $\dim\operatorname{End}(W)=1$. This proves the first assertion.

**Hom and extensions.** Fix $i<j$ among $0,\ldots,t$. Every map $L_{i+1}\to K$ lands in $L_{i+1}$. As $L_j\subseteq L_{i+1}$ and $L_{i+1}$ is rigid, $\operatorname{Ext}^1(L_j,L_{i+1})=0$. The same lifting argument as for the chain gives $\operatorname{Hom}(L_j,K/L_{i+1})=0$ since every map $L_j\to K$ lands in $L_j$. Hence $\operatorname{Hom}(R_j,R_i)=0$.

Every endomorphism of $R_{i,j+1}$ preserves each intermediate $L_h/L_{j+1}$. Its composite from $L_h$ to $K/L_h$ vanishes. The endomorphisms strictly lowering this filtration form a nilpotent two-sided ideal, which vanishes because $\operatorname{End}(R_{i,j+1})$ is a full matrix algebra. A map $R_i\to R_j$ would yield such an endomorphism by projecting to the first quotient and including the last submodule. Thus $\operatorname{Hom}(R_i,R_j)=0$ as well.

The interval pairings give $\chi(R_j,R_i)=0$ and

$$\chi(R_i,R_j)=(b_i^2-b_{i+1}^2)(a_{j+1}^2-a_j^2)-\mathbf 1_{j=i+1} b_j^2a_j^2.$$

The product vanishes since $b_{i+1}>b_i$ implies $a_j=a_{j+1}=1$. Division by $w_iw_j$ gives precisely the stated arrow counts by Hom-orthogonality. The Hom-orthogonal exceptional sequence generates the indicated hereditary category, with inherited extension spaces. The filtration of $K$ gives its class, and the values $F(L_i)=0$, $G(L_i)=-B$ on the internal stages give the asserted restrictions. $\square$ [Hereditary subcategories](../papers/hubery-krause-1310.1907/main.tex#L1397)

### Mixed minima and the end terms of the chain

For a nonempty chain $M=\{1,\ldots,t\}$, the two identities (S) and (S') can be expressed using its end layers. Put $J=\{h:h\notin M\}$ in the perpendicular quiver. Then

$$\begin{aligned}
-\frac{E^{-T}G^T}{B}&=\frac{[Z_t]}{b_t}+\sum_{h\in J}\left(\frac{G(B_h)}{B}T_h+\sum_{i\in M}\frac{n_{hi}}{r_i}[C_h]\right),\\
-\frac{E^{-1}F^T}{A}&=\frac{[Z_0]}{a_1}+\sum_{h\in J}\left(\frac{F(C_h)}{A}S_h+\sum_{i\in M}n_{ih}r_i[B_h]\right).
\end{aligned}$$

Indeed $-G(B_i)/B=1/r_i$ on $M$. In $\sum_{i\in M}T_i/r_i$ substitute $T_i=[C_i]-\sum_h n_{hi}[C_h]$, the socle sequence of an indecomposable injective. Every internal coefficient cancels since $n_{ji}/r_i=1/r_j$ for consecutive $j,i$. This leaves $k-[C_t]/r_t=[V_t]/b_t=[Z_t]/b_t$ and the displayed terms involving $J$. The other identity is dual, using $-F(C_i)/A=r_i$ and $k-r_1[B_1]=[U_1]/a_1$.

**Ambient construction.** We give two families of actual mixed minima. All unspecified arrow weights are one. Each acyclic root has a unique source $s$ and sink $z$ with a triple arrow $s\to z$, so is wild. Each interior simple is regular. Indeed for $v\ge0$ with $v_s\ge v_z$ put $w=\Phi_{\rm amb}v$. The sink equation gives $w_z\ge\sum_{u\ne s} n^{\rm amb}_{uz}v_u$. In reverse topological order each interior vertex $j$ has a successor contributing at least $v_j$ to $\sum_h n^{\rm amb}_{jh}w_h$, where $n^{\rm amb}_{jh}$ counts the ambient arrows $j\to h$. Thus $w_j\ge\sum_h n^{\rm amb}_{hj}v_h$. The source equation gives $w_s\ge 3w_z-v_s\ge w_z$ since $w_z\ge 2v_s$. Reversal gives the inverse cone, so all translates of each interior unit vector are nonnegative. Use $X=S_x$ and $Y=S_y$ at the indicated nonadjacent interior labels, which can be introduced together by mutating those labels from the acyclic seed.

**A mixed minimum with two pattern-2 indices.** Take the core $a\xrightarrow{p}b\xrightarrow{q}c\leftarrow d$, where $(p,q)=(m,1)$ for $m\ge2$, or $(p,q)=(1,2)$. Set $W=pq+q+2$. Besides the core and triple arrow take

$$s\xrightarrow{W}x\to a,\qquad s\to d\to y\xrightarrow{W}z,\qquad c\to z.$$

By contraction the signs are $k_a>W k_s$ and $k_d>W k_z$. Any solution of total dimension at most $W$ has $k_s=k_z=0$. Its support contains $a,d$, hence the whole core by connectedness. The injective at $c$ on this support has dimension $k=(pq,q,1,1)$ and meets both signs. For $q=1$, rigidity on the $m$-arrow edge requires $k_a+k_b\ge m+1$ as in the pattern-2 example, giving the lower bound $W$. For $(p,q)=(1,2)$ the same argument gives $k_b+k_c\ge3$. The only vectors of size below six still possible are $(1,1,2,1)$ and $(1,2,1,1)$, both of Euler norm zero. Thus $k$ minimizes in each case.

Cutting the three edges of the tree gives the following sequences, in order of the edges $ab,bc,dc$. The submodule uses the component on the head side. The paths to $c$ give the injective there, and on the tail side the paths factor through the cut, giving copies of the injective at the tail. The disjoint supports and the single crossing edge give the required orthogonal exceptional pairs. The support count gives completeness of the list.

| $[U_i]$ | $[V_i]$ | $(a_i,b_i)$ | Pattern |
|---|---|---|---|
| $(1,0,0,0)$ | $(0,q,1,1)$ | $(pq,1)$ | 2 |
| $(p,1,0,0)$ | $(0,0,1,1)$ | $(q,1)$ | 2 |
| $(0,0,0,1)$ | $(pq,q,1,0)$ | $(1,1)$ | 1 |

The chain layers have classes $e_a,e_b,e_c+e_d$ with multiplicities $pq,q,1$. In particular the interior quotient has norm four when $q=2$.

**An arrow between the two patterns.** Use $m\ge2$, $W=m+3$ and take the following arrows in addition to $s\to z$ of weight three,

$$s\xrightarrow{W} x\to b,\qquad s\to a\to y\to b\to z,\qquad a\xrightarrow{m}z.$$

The signs are $k_b>W k_s$ and $k_a>k_b$. A solution of size at most $W$ therefore has $k_s=0$ and in the remaining coordinates $(a,b,z)$ its dimensions $(l,u,v)$ satisfy $l>u>0$. The support needs $v>0$ since the single-arrow restriction with $l>u>0$ is decomposable. Rigidity on the $m$-arrow edge gives $l+v\ge m+1$. Equality in a total size of $m+2$ requires $u=1$ and $\{l,v\}=\{1,m\}$, so $l=m,v=1$. But $(m,1,1)$ has Euler norm $1-m$. Thus the injective at $z$ of dimension $k=(m+1,1,1)$ is a minimum.

The first Schofield sequence uses the submodule $(0,1,1)$ and quotient $S_a^{m+1}$. The second uses the submodule $(m,0,1)$ obtained from the direct paths $a\to z$ and has quotient $(1,1,0)$. In the second pair the $m$ coordinate functionals force a map to the submodule from the quotient to vanish, and the identity on $a\to b$ forces a map in the reverse direction to vanish. The Euler pairings from submodule to quotient and from quotient to submodule are respectively $0,-1$. These two sequences give patterns 1 and 2, respectively, with $T_1=e_a,T_2=e_b$ in this enumeration. Thus the perpendicular quiver has one arrow from the pattern-1 index to the pattern-2 index. Here $G(T_2)=1$, so adding the latter index decreases $G(D(I))$.

The checker computes the Euler-dual rows by direct inversion for every predecessor-closed cut. It verifies both dual expansions, the interval pairings, the path and the first end-layer identity in both orientations. With $m=2,3,5,2^{20},2^{100}$ and the interior case $(p,q)=(1,2)$ this gives 22 oriented examples, 102 cuts and 102 intervals. [Mixed checks](checks/p11_mixed_check.py)

### Projecting from one side of a mixed minimum

Use the support category and the constants $d,E,N,H$ of the pattern-1 theorem, and write $J=L\sqcup R$ outside the nonempty chain $M$. Choose $L$ predecessor closed and $R$ successor closed in the whole perpendicular quiver, with $F(C_h)\ge0$ on $L$ and $G(B_h)\ge0$ on $R$. For example $L=Q^c$ and $R=Q\setminus M$ work by convexity. The opposite category exchanges the two choices of side. We use the same letters for objects and their classes in linear formulas.

**One-sided estimate.** Suppose $\|S_h\|_\infty\le W$ for $h\in R$, or $\|T_h\|_\infty\le W$ for $h\in L$, where $W\ge1$. Define

$$J_E=\sum_{i,j}|E_{ij}|,\quad P_W=(1+d J_E W^2)^{d+1},\quad D_W=H(P_W N J_E)^{d+1},\quad U_W=d^2D_W^2.$$

Then

$$\boxed{\|k\|_1\le U_W(1+J_E U_W^2).}$$

In particular this transfers a polynomial bit bound on either indicated set of columns to a polynomial bit bound on the whole minimum. An empty side admits $W=1$.

**Projection.** By duality take the hypothesis on $S_R$. Put

$$\Pi_R(v)=v-\sum_{h\in R}\chi(v,S_h) B_h.$$

This kills $B_h$ for $h\in R$ and fixes the remaining $B_h$. It kills each $S_h$ on $R$ by the projective resolution $S_h=B_h-\sum_j n_{hj}B_j$ and successor closure. Off $R$ it sends $S_l$ to $S_l+\sum_{h\in R}n_{lh}B_h\ge0$. It fixes every $Z_i$, since the layers lie in the span of $k$ and the $C_j$ for $j\in M$, and $\chi(k,S_h)=0$, $\chi(C_j,S_h)=-\delta_{jh}$. Hence the second end-layer identity gives the coordinatewise inequality

$$\Pi_R(-E^{-1}F^T)\ge (A/a_1) Z_0\ge Z_0.$$

The last step uses $-F(Z_0)=A/a_1\in\mathbb Z_{>0}$.

**Propagation.** Let $c$ be the length of the prefix on which $b_i=1$, allowing $c=0$ and $c=t$. Then $a_{c+1}=1$. Write $\Phi_{\rm path}$ for the Coxeter operation of the hereditary path on the $Z_i$, acting in their span, and $\Phi=-E^{-1}E^T$. We claim

$$\Pi_R\Phi Z_i\ge e_{i+1}Z_{i+1}\qquad(0\le i<c).$$

For a vector $v$ in the path span, $\Phi v-\Phi_{\rm path}v$ is right Euler-orthogonal to the path span, by the Coxeter identity in both categories. That orthogonal space has basis $(S_h)_{h\in J}$ by the preceding pairings, independence and dimension. For $h\in L$ the coefficient of $S_h$ in the difference is

$$-\chi(C_h,\Phi v-\Phi_{\rm path}v)=\chi(v,C_h).$$

Indeed $\chi(C_h,k)=0$, and $\chi(C_h,C_j)$ counts paths from $j$ to $h$, zero for $j\in M$. For $v=Z_i$ with $i<c$ this coefficient is nonnegative. With $p_{hj}$ the number of paths from $h$ to $j$, the coefficient at $i=0$ is $p_{h1}$ since $C_1=Z_0$ if $c>0$. For $1\le i<c$, subtracting the two consecutive submodule classes gives $Z_i=C_{i+1}-(a_i/a_{i+1})C_i$. Thus the coefficient is $p_{h,i+1}-(a_i/a_{i+1})p_{hi}\ge0$, since every path to $i$ extends along each of the $a_i/a_{i+1}$ arrows to $i+1$.

On the path itself write $I_i$ for its injective at $i$. From its upper bidiagonal Euler matrix,

$$\Phi_{\rm path} Z_i=e_{i+1} I_{i+1}-I_i=e_{i+1} Z_{i+1}+(e_{i+1}^2-1)I_i.$$

Projecting the difference kills the coefficients on $R$ and preserves nonnegativity of the contributions on $L$. This proves the claim. Dually the projection $v\mapsto v-\sum_{h\in L}\chi(T_h,v)C_h$ applied to $\Phi^{-1}Z_i$ gives at least $e_i Z_{i-1}$ whenever $a_i=1$.

**Bit cost and the remaining tail.** On $R$ the simple Euler entries have magnitude at most $J_E W^2$. Hence there are at most $d J_E W^2$ outgoing arrows at a vertex of $R$, all remaining in $R$. Counting paths of length at most $d-1$ gives $\|B_h\|_\infty\le W(1+d J_E W^2)^d$ for $h\in R$. Since $|\chi(v,S_h)|\le J_E W\|v\|_\infty$, this yields $\|\Pi_R\|_\infty\le P_W$. Also $\|\Phi\|_\infty\le N J_E$. The starting inequality and propagation give

$$\bigg(\prod_{j=1}^i e_j\bigg)\|Z_i\|_\infty\le (H/2)P_W(P_W N J_E)^i\le D_W\qquad(0\le i\le c).$$

The product through $c$ is $a_1/a_{c+1}=a_1$, including for an empty prefix. Thus $a_1\le D_W$ because $Z_c$ is a nonzero integral column. The layers through $c$ have weights $b_i a_{i+1}=a_{i+1}\le a_1$, so their total dimension is at most $U_W$.

If $c=t$ this includes all of $K$. Otherwise $a_{c+1}=1$, $b_{c+1}=m_{c+1}>1$. Write $U=U_{c+1},V=V_{c+1},m=m_{c+1}$. Then $[U]$ is the sum of the layers through $c$, so $\|[U]\|_1\le U_W$. Both $[U]+m[V]$ and $m[U]+[V]$ occur as exceptional classes by the two-vertex calculation, and both meet the two strict inequalities by pattern 2. Minimality of the former forces $\|[V]\|_1\le\|[U]\|_1$. Thus $m=-\chi(U,V)\le J_E U_W^2$, proving the claimed bound. $\square$

**Sign test at the two ends.** In the same notation, put $u=A/a_1$, $v=B/b_t$ and define

$$\widehat Z_0=Z_0-\sum_{h\in R}\chi(B_h,Z_0)S_h,\qquad
\widehat Z_t=Z_t-\sum_{h\in L}\chi(Z_t,C_h)T_h.$$

These are signed exceptional classes. We have

$$\begin{aligned}
-E^{-1}F^T&=u\widehat Z_0+\sum_{h\in L} F(C_h)S_h+\sum_{h\in R}(-F(B_h))S_h,\\
-E^{-T}G^T&=v\widehat Z_t+\sum_{h\in R} G(B_h)T_h+\sum_{h\in L}(-G(C_h))T_h.
\end{aligned}$$

Consequently $\widehat Z_0\ge0$ gives $\|S_h\|_\infty\le H/2$ on $R$, and $\widehat Z_t\ge0$ gives $\|T_h\|_\infty\le H/2$ on $L$. Either case gives the preceding bound with $W=H/2$.

**Proof.** The $B_h$ on $R$ in exceptional order can precede $Z_0=U_1$. Indeed $\operatorname{Hom}(Z_0,B_h)=0$ by $K\twoheadrightarrow Z_0$ and $B_h\in K^\perp$. Also $\chi(Z_0,B_h)=-b_1\chi(B_1,B_h)=0$ since there is no path from $h$ to $1$. Moving $Z_0$ to the left across this sequence by exceptional-pair mutations gives its signed class modulo the span of $B_R$, with zero pairing against each $B_h$ on the left. This uniquely specifies $\widehat Z_0$, since $S_R$ spans the same lattice by successor closure and $\chi(B_j,S_h)=\delta_{jh}$. Duality gives the assertion for $\widehat Z_t$.

For $h\in R$ write $p_{1h}$ for the path count from $1$ to $h$. Resolve $S_i=B_i-\sum_j n_{ij}B_j$ on the chain. The internal terms telescope because $r_i n_{i,i+1}=r_{i+1}$. In the outside terms use the expansion of each projective into simples. Every path from $1$ to $h$ leaves the chain exactly once, through an arrow into $R$, so

$$\sum_{i\in M}r_i S_i=r_1 B_1-\sum_{h\in R}r_1 p_{1h} S_h.$$

Now $Z_0=a_1 k-b_1 B_1$ gives $\chi(B_h,Z_0)=a_1m_h-b_1p_{1h}$. Thus

$$\widehat Z_0/a_1=k-\sum_{i\in M}r_i S_i-\sum_{h\in R}m_h S_h.$$

Substitution into (S') proves the first identity since $F(C_i)=-Ar_i$ on $M$ and $F(C_h)+A m_h=-F(B_h)$. The second follows in the opposite category. For every pattern-1 index we have $F(B_h)=(ma-b)p-av<0$ by $ma-b=(a^2-1)/b$ and $ap<bv$, and dually $G(C_h)<0$. The estimates now follow from nonnegativity of the other summands and the maximum norm bound $H/2$ on each left side. $\square$

There is a separate bound for the columns with strict positive pairing on their own side. If $G(B_h)>0$, the coevaluation $B_h\to Y^{G(B_h)}$ must be monic. An epimorphism would make $\operatorname{Ext}^1(K,Y^{G(B_h)})\ne0$ a quotient of $\operatorname{Ext}^1(K,B_h)=0$. The monomorphism gives $\operatorname{Ext}^1(B_h,W)=0$ for all $W$ on the support by heredity and $W\in Y^\perp$. Thus $B_h$ is projective there and $\|S_h\|_\infty\le\|B_h\|_\infty\le N$. Dually, $F(C_h)>0$ gives an epimorphism $X^{F(C_h)}\twoheadrightarrow C_h$, injectivity of $C_h$ on the support and $\|T_h\|_\infty\le N$.

### A mixed minimum forcing both outside blocks

Let $m,n\ge2$ and $W=m+n+2$. Use the four core vertices $a,b,c,d$ with arrows

$$a\xleftarrow{m} b\longrightarrow c\xleftarrow{n} d.$$

Add $s,x,y,z$ with arrows $s\xrightarrow{3}z$, $s\xrightarrow{W}x\to a$, $s\to b$, $s\to d\to y\xrightarrow{W}z$, $a\to z$ and $c\to z$. The unique-source and unique-sink cone argument above applies. Mutate $x,y$ to introduce the compatible regular simples $X=S_x,Y=S_y$. In the contraction, $k_x=Wk_s$ and $k_y=Wk_z$ in ambient coordinates. The two strict signs therefore require $k_a>Wk_s$ and $k_d>Wk_z$. Among candidates of total dimension at most $W$ in the contraction, both exterior coordinates vanish. Indecomposability then forces the whole core into the support. The restricted rows are $F=-e_a^T$ and $G=-e_d^T$.

Rigidity on the two outer edges gives $k_a+k_b\ge m+1$ and $k_c+k_d\ge n+1$. The vector $k=(m,1,1,n)$ attains both inequalities. Use the $m$ coordinate inclusions on $b\to a$, the identity on $b\to c$, and the $n$ coordinate projections on $d\to c$. These force every endomorphism to be scalar. The Euler norm is one, so the representation is exceptional and minimizes total dimension.

Number the three Schofield sequences in the order of the edges $ba,bc,dc$. At each cut use the submodule on the head side. The factors in the table are exceptional by the same coordinate-map argument and the Euler norm. Their supports are disjoint, with all crossing arrows from the quotient side to the submodule side, and the displayed representation has nonzero crossing maps. These three sequences exhaust the support count.

| $h$ | $[U_h]$ | $[V_h]$ | $(a_h,b_h)$ | $\Delta_h$ |
|---|---|---|---|---|
| 1 | $(0,1,1,n)$ | $(1,0,0,0)$ | $(1,m)$ | $n$ |
| 2 | $(m,1,0,0)$ | $(0,0,1,n)$ | $(1,1)$ | $-mn$ |
| 3 | $(0,0,0,1)$ | $(m,1,1,0)$ | $(n,1)$ | $m$ |

Here $M=\{2\}$. Since $F(C_1)=1-m^2<0$ and $G(B_3)=1-n^2<0$, the unique split is $R=\{1\}$ and $L=\{3\}$. Both of the potentially problematic zero pairings occur, $G(B_1)=F(C_3)=0$. We have $B_1=S_1=e_a$ and $C_3=T_3=e_d$. The end layers are $Z_0=(m,1,0,0)$ and $Z_t=(0,0,1,n)$, so the sign test gives

$$\widehat Z_0=Z_0-m e_a=e_b,\qquad \widehat Z_t=Z_t-n e_d=e_c.$$

### Both end projections can be negative

**Proposition.** There is a minimum of total dimension $14$ for which the unique admissible split gives $\widehat Z_0=-e_1$ and $\widehat Z_t=-e_3$.

**Ambient quiver.** Use six core vertices $0,\ldots,5$ and four others $s,x,y,z$. Take

$$0\to x\to1,\quad 2\xrightarrow{2}1,\quad 0\to4,\quad 3\to y\to4,\quad 3\xrightarrow{2}5.$$

Add the triple arrow $s\to z$, unit arrows from $s$ to $0,2,3$, unit arrows from $1,4,5$ to $z$, and arrows $s\xrightarrow{14}1$ and $3\xrightarrow{14}z$. This has unique source $s$ and sink $z$, so the invariant cones above give regularity of $X=S_x$ and $Y=S_y$. Mutating the nonadjacent $x,y$ from the acyclic seed gives the compatible pair. In $\mathcal H={}^\perp X\cap Y^\perp$ we contract $0\to x$ and $y\to4$. Thus $F(k)=k_0-k_1$, $G(k)=k_4-k_3$, and the core in the contraction is

$$2\xrightarrow{2}1\leftarrow0\longrightarrow4\leftarrow3\xrightarrow{2}5.$$

Any feasible vector has $k_1,k_3>0$. At total dimension at most $14$, rigidity on the two 14-arrow edges forces $k_s=k_z=0$ by the two-vertex lower bound.

**Minimality.** A feasible exceptional module on the core must meet both halves. Delete the single arrow $0\to4$. The two restrictions are rigid by projection of the change-of-basis differential. Every indecomposable summand on the left meets vertex $0$, since a summand vanishing there would split off from the whole representation. As $k_1>k_0$, some summand has dimensions $(a,b,c)$ on $(0,1,2)$ with $b>a>0$. This summand is exceptional, so

$$(b-c)^2=1+a(b-a).$$

If $a+b+c\le7$ then $a\le3$. For $a=1$ the right side is $b$, so $b=4$ and $c=2$. For $a=2$ the possibilities for the right side are $3,5,7$. For $a=3$ we would have $b=4,c=0$, which fails the equation. Thus the left half needs at least seven dimensions. Duality with $(0,1,2)$ corresponding to $(4,3,5)$ gives the same bound on the right.

Take $k=(1,4,2,4,1,2)$. On the left the two maps from vertex $2$ include the two copies of the plane into their direct sum, and $0\to1$ sends $1$ to $(e_1,e_2)$ for a basis $e_1,e_2$ of the plane. Endomorphisms have the same plane map on both copies. Preserving the indicated line forces that map to be scalar. Take the dual on the right and the identity on the joining arrow, making the two scalars equal. Each half has Euler norm one and the joining arrow subtracts one, so the whole module is exceptional. This attains the minimum. The size-seven calculation and the uniqueness of the exceptional module on each half also fix the minimizing isomorphism class, since every nonzero joining map gives the same class up to scaling.

**Schofield sequences.** The five rows below number the indices of the perpendicular quiver from one. The coordinates of the classes follow the core labels from zero.

| $h$ | $[U_h]$ | $[V_h]$ | $(a_h,b_h)$ | $\Delta_h$ |
|---|---|---|---|---|
| 1 | $(1,0,0,4,1,2)$ | $(0,2,1,0,0,0)$ | $(1,2)$ | $6$ |
| 2 | $(0,3,2,0,0,0)$ | $(1,1,0,4,1,2)$ | $(1,1)$ | $-9$ |
| 3 | $(1,4,2,0,0,0)$ | $(0,0,0,4,1,2)$ | $(1,1)$ | $-9$ |
| 4 | $(1,4,2,1,1,0)$ | $(0,0,0,3,0,2)$ | $(1,1)$ | $-9$ |
| 5 | $(0,0,0,2,0,1)$ | $(1,4,2,0,1,0)$ | $(2,1)$ | $6$ |

In row 1 take the full spaces at $1,2$ as submodule. In the ordered basis $(e_1,e_2)$ of the space at $2$ this gives two copies of $V_1$. The quotient is the right half with the isomorphism $0\to4$. In row 2 take the right half, the space at $0$ and the line spanned by $(e_1,e_2)$ at $1$. The quotient $U_2$ has the two inclusions followed by projection modulo that line. Any endomorphism on its generating space at $2$ must preserve the kernel line under the doubled map, so is scalar. Row 3 is the cut at $0\to4$. Duality gives rows 4 and 5. All factors have scalar endomorphisms and Euler norm one. For row 2, the images from $2$ span the quotient at $1$, and the arrow from $0$ spans the submodule there. Thus both Hom spaces vanish between the factors. The other pairs have disjoint support or follow by duality. In row order, $\chi(V_h,U_h)=0$ throughout and $-\chi(U_h,V_h)=2,1,1,1,2$. These nonsplit sequences exhaust the five given by the support count.

**Signs.** Here $A=B=3$. The pattern-2 chain consists of rows $2,3,4$ in that order. The first row has $F(C_1)=-4$ and the last $G(B_5)=-4$, forcing $R=\{1\}$ and $L=\{5\}$. The top and socle identities give $S_1=B_1=V_1$ and $T_5=C_5=U_5$, with $G(B_1)=F(C_5)=0$. The end layers are $Z_0=U_2$ and $Z_t=V_4$. As $\chi(B_1,U_2)=\chi(V_4,C_5)=2$,

$$\widehat Z_0=U_2-2V_1=-e_1,\qquad \widehat Z_t=V_4-2U_5=-e_3.$$

In particular, the positive coefficients on the outside columns coexist with two strictly negative contributions from signed roots. $\square$

### One strict inequality with prescribed support and the bridge test

Work in the quiver presentation of $\mathcal H={}^\perp X\cap Y^\perp$. On any full subquiver we use the ambient rows $F(U)=\chi(X,U)$ and $G(U)=\chi(U,Y)$ restricted to its vertices. Extension by zero is full, exact and extension closed. Write $|U|$ for total dimension.

**One-sign lemma.** In a connected full subquiver of rank $d$ with Euler matrix $E_0$, one can decide in polynomial bit time whether an exceptional $U$ with $F(U)<0$ is positive at every vertex of a prescribed set. The same holds for $G$. In infinite representation type it suffices for $F$ to test the preprojectives $\sigma^{-b}P_i$ with $0\le b\le 4d^2+d$, where $\sigma$ is translation for the subquiver. In fact every feasible $U$ has its support contained in the support of a negative member of this list. For $G$ use the preinjectives. In finite type test the Dynkin list.

**Sincerity of the slices.** With $\Psi=-E_0^{-1}E_0^T$, set

$$H(z)=(E_0+z E_0^T)^{-1}=\sum_{b\ge0} z^b E_0^{-1}(-E_0^TE_0^{-1})^b.$$

Row $i$ of the coefficient at $b$ is $(\Psi^{-b}[P_i])^T$. Thus in infinite type every coefficient is nonnegative. We claim all entries are strictly positive from $b=4d^2+d$ onwards.

First suppose the quiver is affine, of rank $d_0$. The integral Euler norm modulo its primitive null root $\delta$ is the Dynkin norm obtained by deleting a vertex of mark one. Indeed each residue has a unique integral representative vanishing at that vertex, and the quadratic form is unchanged by adding $\delta$. There are at most $4d_0^2$ classes of norm one by the finite root counts. The invertible isometry $\Psi^{-1}$ permutes these classes, so for each $i$ some $1\le h\le4d_0^2$ has $\Psi^{-h}[P_i]=[P_i]+c\delta$. The Coxeter operator fixes $\delta$, and $\Psi^h[P_i]$ is a nonpositive, nonzero vector by the projective boundary formula. Thus $c>0$. Applying $\Psi^{-b}$ to the equality shows strict positivity at every index $b+h$ with $b\ge0$.

Every connected infinite-type quiver contains a connected affine subdiagram, allowing deletion of arrows. A double edge or a simple cycle suffices. In a simple tree take a vertex of degree at least four with four neighbors, or two trivalent vertices with the path between them and two extra neighbors at each end. With one trivalent vertex, the three arm lengths plus one, in increasing order, dominate one of $(2,3,6),(2,4,4),(3,3,3)$ by the Dynkin list. These choices give the affine diagrams of types $D,E$. [Root systems and hereditary conventions](../../writeup/acyclicity.tex#L258)

Adding arrows while preserving acyclicity preserves each coefficientwise lower bound. For added arrow matrix $D$ the new series $H'$ satisfies $H'=H+H(D+zD^T)H'$, with both inverse series nonnegative. To add one adjacent vertex, arrange its row and column last. The new matrix to invert and its inverse have the forms

$$\begin{pmatrix}H^{-1}&-u\\-v&1+z\end{pmatrix},\qquad
\begin{pmatrix}H+HuJvH&HuJ\\JvH&J\end{pmatrix},\qquad J=(1-(vHu-z))^{-1}.$$

Here $u,v$ are nonnegative polynomial columns and rows with the two opposite incidence multiplicities as constant and linear coefficients. The constant term of $vHu$ counts directed paths leaving and returning to the new vertex, hence is zero. For an incident old vertex $i$ we have $vHu\ge zH_{ii}$ coefficientwise. In particular $vHu-z$ has nonnegative coefficients since $H_{ii}(0)=1$. If all coefficients of $H$ are entrywise positive from a threshold $b_0\ge1$ onwards, then $J$ is nonnegative, has constant term one and has positive coefficients from $b_0+1$ onwards by the geometric series. The two off-diagonal blocks also have positive coefficients from $b_0+1$ onwards, by a single incident arrow and the constant term of $J$. This proves the claim by adjoining vertices in connected order.

**Detecting the sign.** On the full subquiver the contravariant functor $D_X(U)=\operatorname{Ext}^1(X,U)^*$ is left exact by ambient heredity. It is represented by the module $R$ with $R_i=D_X(P_i)$ and arrow maps obtained by applying $D_X$ to the projective maps in reverse direction. Indeed the resulting identification on sums of projectives extends to every $U$ by taking kernels for a projective presentation. By the exceptional-pair dichotomy, for exceptional $U$,

$$F(U)<0\quad\Longleftrightarrow\quad\operatorname{Hom}(U,R)\ne0.$$

Fix such a $U$ and a summand $V$ of $R$ receiving a nonzero map from it. Put $b_0=4d^2+d$. If $V$ is preprojective of index less than $b_0$, separation and directedness of the preprojective component put $U$ itself in the tested list. Otherwise $\sigma^{b_0}V$ in the derived category is a nonzero module. Some $P_i$ maps to it, so $\sigma^{-b_0}P_i$ maps to $V$. This exceptional preprojective has negative $F$ and is sincere by the preceding calculation. This proves the support assertion. The opposite argument gives the test for $G$. [Transjective conventions](../../writeup/acyclicity.tex#L260)

For a bound uniform over subquivers, let $d$ now denote the full rank and $T$ the total arrow multiplicity. Both inverse Euler matrices have maximum row sums at most $N_0=d(1+T)^d$ by path counting. Each Coxeter step in either direction has maximum row sum at most $(1+T)N_0$ in absolute values. Thus, with $s=4d^2+d$, every tested module has total dimension at most

$$D_0=d N_0((1+T)N_0)^s.$$

This also covers the Dynkin list by the positive-root count and the finite orbit procedure above. The bit length and the number of matrix operations are polynomial in the rank and the binary input size. The representing module only enters the proof. $\square$

**Bridge criterion.** Suppose the vertex set is partitioned into $A,D$, with $F$ zero on $D$ and $G$ zero on $A$. Suppose the only crossing arrows join $b\in A$ to $c\in D$ with multiplicity $m\ge1$, in either orientation. Then a two-sign exceptional solution exists exactly when the component of $b$ in $A$ admits an exceptional $U$ with $F(U)<0$, $U_b\ne0$, and the component of $c$ in $D$ admits an exceptional $V$ with $G(V)<0$, $V_c\ne0$. These tests are polynomial and a minimum has total dimension at most $D_0(1+TD_0^2)$.

**Proof.** A solution meets both sides. The restriction to either side is rigid by projection of the change-of-basis differential. Every indecomposable summand on the first side meets $b$, since otherwise it would split off the entire solution. By additivity some such exceptional summand has negative $F$. The second side gives the dual assertion. Conversely use modules from the two finite tests. Their disjoint supports give Hom-orthogonality and the crossing arrows give precisely $q=m\dim U_b\dim V_c$ extensions in the crossing direction and zero in the other. The two-vertex construction produces an exceptional class $[U]+q[V]$, satisfying both strict signs in either orientation. Since $q\le TD_0^2$ the claimed bound follows. $\square$

### Gluing at a cut vertex

**Lemma.** Let $f$ be any linear functional on dimension vectors of a finite acyclic quiver and let $v$ be a vertex. If an exceptional $K$ with $f(K)<0$ meets $v$, one can choose such a $K$ with $\dim K_v=1$.

**Proof.** Among such objects minimize $r=\dim K_v>0$, breaking ties by total dimension. Work on the support of the minimum, so $K$ is sincere. A simple minimum already gives the conclusion. In each Schofield sequence

$$0\longrightarrow V^b\longrightarrow K\longrightarrow U^a\longrightarrow0$$

put $m=\dim\operatorname{Ext}^1(U,V)>0$. The two factors are exceptional and each has smaller total dimension. By additivity at least one is $f$-negative, and every negative factor vanishes at $v$ by the two minimizations. Thus exactly one factor meets $v$.

If $U$ meets $v$, then $f(V)<0$. The rank-two norm equation gives $b/a\le m$ and hence

$$f(U)+m f(V)\le f(K)/a<0.$$

The exceptional class $[U]+m[V]$ has dimension $r/a$ at $v$. Minimality gives $a=1$ and $\dim U_v=r$. If $V$ meets $v$, use $a/b\le m$ and $m[U]+[V]$ to obtain $b=1$ and $\dim V_v=r$.

Consequently the $v$-coordinate is divisible by $r$ throughout the integral span of the two factors of **every** Schofield sequence of $K$. To apply this to the whole Bongartz completion, start with any indecomposable summand $B$ of its basic complement. In the support category a sincere exceptional $K$ is faithful. Ringel's Lemmas 3.3–3.4 give an exceptional pair $(B,K)$ and an embedding of $B$ in a direct sum of copies of $K$. The full exact abelian extension-closed subcategory generated by $B,K$ is hereditary of rank two. By Lemma 3.2 the embedding implies that $K$ is nonsimple there. Its two simple objects in exceptional order, say $U,V$, therefore supply one of the sequences above. Indeed $K$ has a filtration by these simples, with all copies of $V$ at the bottom since $\operatorname{Ext}^1(V,U)=0$. Both multiplicities are positive by indecomposability and nonsimplicity. The module $B$ also has a filtration by $U,V$ in that same category, so $[B]$ is in their integral span. This works for each summand separately. [Ringel, proof of Theorem 3.1 and Lemmas 3.2–3.4, pp. 6–9](https://www.math.uni-bielefeld.de/~ringel/opus/exc-obj.pdf)

For clarity, if $K=P_i$ is projective, use the other indecomposable projectives as the complement, as in Ringel's projective case. Sincerity gives a path from $i$ to each $j$. Prefixing paths by one such path embeds $P_j$ into $P_i$. For $j\ne i$ acyclicity gives $\operatorname{Hom}(P_i,P_j)=0$, and projectivity gives the required extension vanishing. Thus the same rank-two argument applies. Equivalently, for support size at least two one can use the dual Bongartz completion here by applying the argument to $K^*$ in the opposite category when $K$ is not injective. In the projective-injective case the direct projective argument applies as stated.

The basic Bongartz summands together with $K$ form a tilting basis on the support. Its entire $v$-row is divisible by $r$, so unimodularity forces $r=1$. [Rank-two calculation](#testing-supports-of-size-at-most-two) · [Simultaneous bases](#a-simultaneous-bit-bound-in-pattern-1) $\square$

**Cut-vertex criterion.** Partition the vertices of $\mathcal H$ into $A,\{v\},D$ with no arrows between $A$ and $D$. Assume $G|_A=F|_D=0$, allowing arbitrary values of both rows at $v$. The two strict inequalities have an exceptional solution exactly when the following two tests pass.

* On $A\cup\{v\}$ there is an exceptional $U$ with $F(U)<0$ meeting $v$.
* On $D\cup\{v\}$ there is an exceptional $V$ with $G(V)<0$ meeting $v$.

Each test uses the one-sign lemma on the component of $v$, so the decision takes polynomial bit time. On success some solution has dimension one at $v$.

**Proof.** A feasible indecomposable must meet $v$, since otherwise its connected support would lie on one side where one row vanishes. Restriction to each side including $v$ preserves rigidity by projecting the change-of-basis differential. Any summand of a restriction that vanishes at $v$ splits off from the whole module. Thus every summand meets $v$, and additivity of the respective row gives a negative summand on each side.

Conversely use the lemma to take $\dim U_v=\dim V_v=1$. Identify the two lines to form a representation $K$. There are no other shared vertex spaces or arrows. Its endomorphisms are pairs of scalars agreeing on the common line, and $\chi(K,K)=\chi(U,U)+\chi(V,V)-1=1$. Thus $K$ is exceptional. The values $F(K)=F(U)$ and $G(K)=G(V)$ give the two signs. This includes the case when both chosen modules are $S_v$. $\square$

For general equal vertex dimensions, identify $U_v$ with $V_v$ via $J$. Restricting the two-term endomorphism complex to the sides gives

$$0\to\operatorname{End}(K)\to\operatorname{End}(U)\oplus\operatorname{End}(V)
\xrightarrow{(P,Q)\mapsto JP_v-Q_vJ}\operatorname{Hom}_{\mathbf k}(U_v,V_v)
\to\operatorname{Ext}^1(K,K)\to\operatorname{Ext}^1(U,U)\oplus\operatorname{Ext}^1(V,V)\to0.$$

Indeed the arrow terms split and the vertex terms have cokernel the displayed space of linear maps, by taking the difference at $v$. This is also the gluing rule obtained by splitting $v$ into two vertices and placing the isomorphism $J$ on the new arrow. In particular, if $U$ is exceptional with $\dim U_v=r>0$, one can glue it to $r$ copies of an exceptional module with one-dimensional space at $v$. The latter endomorphisms act as the full matrix algebra at $v$, giving surjectivity and a scalar kernel.

**Dimension in a minimum.** For every $m\ge2$ consider

$$z\to a\to b\xrightarrow{m}c\to d,\qquad F=-k_z,\quad G=-k_d.$$

We also use vertex letters for dimensions. Every solution has full support by connectedness. The vector $(1,1,1,m,m)$ is exceptional using identities on the single arrows and the $m$ coordinate inclusions on $b\to c$. The endomorphisms are scalar and the Euler norm is one. Every solution of size at most $2m+3$ satisfies $\max(b,c)>(m-1)\min(b,c)$ by rigidity on the middle edge, as in the weighted path example. Hence $\min(b,c)=1$, since otherwise $b+c\ge 2m+1$. Indecomposability gives $z\le a$ and $d\le c$.

If $c=1$, then $b\ge m$, $d=1$ and $a\le m$ by the size bound. When $b>m$ a nonzero functional at $b$ annihilating the incoming image and a nonzero vector in the common outgoing kernel give a nonscalar endomorphism supported at $b$. Thus $b=m$. The Euler norm equation now gives $z(z-a)+a(a-m)=0$, forcing $z=a=m$. This exceeds the size bound. Therefore $b=1$ and $c\ge m$. If $c>m$, the same endomorphism argument at $c$ forces $d=c$, again too large. With $c=m$ the norm equation reduces to

$$z(z-a)+a(a-1)=d(m-d).$$

In fact the combined map on $b\to c$ has full rank by rigidity of this edge restriction. Hence the one-dimensional space at $b$ acts by the same scalar on all of $c$, and $c\to d$ is surjective. The restriction on $z\to a\to b$ cannot have a summand vanishing at $b$. The interval classification on this path gives $z=a=1$ since $b=1$ and both earlier spaces are nonzero. Thus $d=m$. This proves uniqueness of the minimizing vector. The larger exceptional vector $(m,m,m,1,1)$ uses the coordinate projections on $b\to c$ and has $c=1$.

For an ambient realization take the longer path $s\xrightarrow{W}x\to z\to a\to b\xrightarrow{m}c\to d\to y\xrightarrow{W}t$ with three additional arrows $s\to t$ and $W=2m+3$. The weighted path cones give regularity of the compatible simples $S_x,S_y$. The strict signs after contraction are $k_z>Wk_s$ and $k_d>Wk_t$. Every minimum has size at most $W$ by extension of the displayed vector by zero. Thus the two exterior coordinates vanish, recovering exactly the five-vertex minimum on the indicated full subquiver.

### Marked sets and larger separators

**Marked-set lemma.** Let $S$ be a set of vertices and $f$ any linear functional. If an exceptional $K$ meeting $S$ has $f(K)<0$, there is such a witness with

$$h(K)=\sum_{v\in S}\dim K_v=1.$$

Indeed, minimize positive $h(K)$ and then total dimension. In the cut-vertex proof replace the coordinate at $v$ by $h$. Every negative factor has $h=0$. If $U$ meets $S$ then $U+mV$ in classes has negative value and marked sum $h(K)/a$, so $a=1$. The other case gives $b=1$. The marked sum on every Bongartz summand is therefore divisible by $h(K)$. The restriction of $h$ to the support lattice takes value one on a marked coordinate vector. Its values on a lattice basis must have gcd one, proving the lemma. This also works after deleting any subset of the vertices. [Cut-vertex argument](#gluing-at-a-cut-vertex)

**Prescribing two positive marks.** For an unrestricted linear functional, requiring both marks to occur can force arbitrarily large gcd. Take $m\ge2$ arrows from each of $v,w$ to the sink $z$ and no other edges. Write the three dimensions as $a,b,c$, with $a,b>0$, and set

$$f=2m(m^2-1)(a+b)-(2m^2-1)c.$$

The unique negative exceptional vector meeting both marks is $(m,m,2m^2-1)$. To see this, reflect at $z$. The new dimension $t=m(a+b)-c$ is nonnegative, and the reflected indecomposable still meets both marks. Thus $t>0$ and $a,b\le mt$, since a complement to the images at either sink would split off. The inequality is $(2m^2-1)t<m(a+b)$. Put $d_1=mt-a$, $d_2=mt-b$. Then $m(d_1+d_2)<t$ and the Euler norm equation gives

$$t^2-1=a d_1+b d_2\le mt(d_1+d_2)\le t(t-1).$$

So $t=1$ and $d_1=d_2=0$. Conversely the projective at $z$ in the reversed quiver has these dimensions and reflects back to the required exceptional module. This calculation concerns arbitrary rows. The marked-set lemma allows a witness on just one mark, here $(1,0,m)$ or $(0,1,m)$.

**Gluing over a full subquiver.** Partition the vertices as $A,S,D$, with no edges between $A,D$. Let $U,V$ be modules on $A\cup S,S\cup D$ with an identification of their restrictions to $S$ with a single module $W$. Write $K$ for the glued module. Its two-term endomorphism complex is the kernel of the difference of restrictions from the direct sum of the two side complexes to the complex on $S$. This difference is surjective in both degrees, since each vertex or arrow block on $S$ extends as a linear map by zero on the other blocks. The resulting sequence is

$$\begin{aligned}
0\to\operatorname{End}(K)&\to\operatorname{End}(U)\oplus\operatorname{End}(V)
\xrightarrow{\mathrm{res}_U-\mathrm{res}_V}\operatorname{End}(W)\\
&\to\operatorname{Ext}^1(K,K)\to\operatorname{Ext}^1(U,U)\oplus\operatorname{Ext}^1(V,V)\to\operatorname{Ext}^1(W,W)\to0.
\end{aligned}$$

Consequently, for $K\ne0$, exceptionality is equivalent to rigidity of both sides and surjectivity with scalar kernel of the displayed difference on endomorphisms. Necessity of rigidity on the sides follows by the restriction argument for the change-of-basis differential. Sufficiency follows from exactness. For an independent $S$ the middle target is $\bigoplus_{i\in S}\operatorname{End}(W_i)$.

**Different supports on a two-vertex separator.** Use the quiver

$$a\to b\xrightarrow{2}c\to e\leftarrow d\leftarrow a,\qquad F=k_a-k_b,\quad G=k_e-k_d.$$

Let $A=\{a,b\}$, $S=\{c,d\}$ and $D=\{e\}$. On $S\cup D$ the indecomposables are the intervals of $c\to e\leftarrow d$, so the only $G$-negative one is $S_d$. On $A\cup S$ a module meeting just $d$ among the marks is supported on $d\leftarrow a\to b$. Every indecomposable there meeting $d$ has $k_a\ge k_b$. Thus the two sides have no pair of negative indecomposables with the same nonempty marked support.

Nevertheless $(1,4,2,1,0)$ in order $a,b,c,d,e$ is exceptional and satisfies both signs. Identify the space at $b$ with the sum of two copies of the plane at $c$, use the two projections, send $1$ at $a$ to $(e_1,e_2)$ at $b$, and use the identity from $a$ to $d$. Commutation with the projections forces the same plane endomorphism on the two copies. The chosen line forces that plane endomorphism to be scalar. The Euler norm is one. The restriction to $S\cup D$ is $S_c^2\oplus S_d$.

To realize the rows in the two-sign problem, subdivide $a\to b$ and $d\to e$ by $x,y$ respectively. Take the two nonadjacent simples $S_x,S_y$. The ambient quiver is wild by the all-ones Euler norm. Its Coxeter polynomial is $z^7-3z^6-3z^5-5z^4-5z^3-3z^2-3z+1$. For $v_j=M^jv_0$, $M$ the Coxeter matrix or its inverse, direct multiplication gives the following coordinate minima from $j=0$ through $6$, in the two directions respectively.

| $v_0$ | Forward | Backward |
|---|---|---|
| $e_x$ | $0,0,0,2,6,27,108$ | $0,0,0,0,0,2,9$ |
| $e_y$ | $0,0,0,3,14,54,222$ | $0,0,0,0,0,5,18$ |

In all cases $v_6$ dominates $v_0,\ldots,v_5$ coordinatewise, as is also seen by multiplying the six powers. The recurrence preserves nonnegativity and that dominance, proving regularity of both simples. Contraction gives the indicated quiver and rows. [Contraction](#a-rank-test-for-simple-endpoints)

### Collapsing a prescribed boundary category

Let $A,S,D$ partition the vertices of the acyclic presentation of $\mathcal H$, with no arrows between $A$ and $D$. Work over an algebraically closed field $\mathbf k$. Write $m_{ij}$ for the arrow multiplicities. Assume $G|_A=F|_D=0$ when applying the cut-vertex criterion below.

**Theorem.** Prescribe pairwise nonisomorphic indecomposables $W_1,\ldots,W_h$ on the full subquiver on $S$ with $\bigoplus_j W_j$ rigid. Let $\mathcal D$ be their wide closure, the smallest full subcategory closed under kernels, cokernels and extensions containing them. Write $Z_1,\ldots,Z_h$ for its simple objects in exceptional order, and $z_{si}=\dim(Z_i)_s$. The full subcategory of representations whose restriction to $S$ belongs to $\mathcal D$ is exactly equivalent to the finite-dimensional representations of the following quiver.

* Keep the vertices and arrows outside $S$. Replace $S$ by $u_1,\ldots,u_h$ with $\dim\operatorname{Ext}^1_{\mathcal D}(Z_i,Z_j)$ arrows $u_i\to u_j$.
* At each outside vertex $b$ use $\sum_{s\in S}m_{bs}z_{si}$ arrows $b\to u_i$ and $\sum_{s\in S}z_{si}m_{sb}$ arrows $u_i\to b$.
* For either row $f=F,G$ use the old outside coefficients and set $f'_{u_i}=\sum_{s\in S} f_s z_{si}$.

The equivalence preserves Hom, first extensions and the values of both rows. For the prescribed boundary types, write $w_j=[W_j]$ in the $Z_i$ basis. An exceptional representation of the new quiver corresponds to one with restriction $\bigoplus_j W_j^{t_j}$ precisely when its new vertex dimensions are $\sum_j t_j w_j$. To use all types impose $t_j\in\mathbb Z_{>0}$. Every exceptional representation of the original quiver with these boundary types occurs this way. The change in rank is $-|S|+h$.

**Proof.** By acyclicity of the endomorphism quiver, order the summands of the prescribed rigid sum into an exceptional sequence. Its wide closure is hereditary of rank $h$, equivalent to the module category of the acyclic quiver given by the simple extension spaces. The classes $w_j$ form a lattice basis since their Euler matrix is upper unitriangular. This also proves $h\le |S|$. For $h=|S|$ completeness gives the entire category on $S$. [Hubery–Krause, hereditary subcategories and completeness](../papers/hubery-krause-1310.1907/main.tex#L1397)

Denote a module in the new boundary coordinates by $N$ and its image in $\mathcal D$ by $\bar N$. Evaluation $N\mapsto\bar N_s$ is exact. For the boundary path algebra $\Lambda$ this functor is naturally $P\otimes_\Lambda N$ for a finite right projective $P$. Indeed take $P$ to be the value of the functor on the left regular module, with right action from right multiplications. The natural tensor formula on free modules extends by cokernels of free presentations. Exactness makes $P$ flat, hence projective over the finite-dimensional algebra. Evaluating on each simple determines the multiplicity of the corresponding right projective as $z_{si}$. Choosing a decomposition once gives natural identifications

$$\bar N_s\simeq\bigoplus_{i=1}^h N_{u_i}^{\,z_{si}}.$$

Consequently the unrestricted linear map on each arrow incident to the boundary is precisely a list of independent blocks with the multiplicities displayed above. Naturality identifies the conditions on morphisms block by block. Conversely identify the restriction of an original module with some $\bar N$ and read off the blocks. This gives an exact equivalence. The original full subcategory is extension closed because restriction is exact and $\mathcal D$ is extension closed. Thus extensions computed there agree with the ambient ones. The same dimension identities give the row formulas.

Restriction of a rigid module to an induced subquiver is rigid by the change-of-basis differential. Hence the module on the new boundary vertices is rigid. The given sum with multiplicities $t_j$ is also rigid. Two rigid representations of a fixed dimension vector on a quiver are isomorphic because their orbits are open in the same irreducible affine space. This proves the condition on the boundary dimensions. $\square$

**Acyclicity and support.** Test the displayed quiver for acyclicity before using hereditary algorithms for finite acyclic quivers. Equivalently, in the directed graph on $u_1,\ldots,u_h$ start with its internal arrows and add an edge $u_i\to u_j$, allowing $i=j$, for every directed return through one or more outside vertices. Such a return is an original directed path from a vertex of $\operatorname{supp} Z_i$ to one of $\operatorname{supp} Z_j$ with nonempty interior lying wholly outside $S$. The test succeeds exactly when this graph is acyclic. This follows by compressing and expanding the outside portions of directed closed walks, since the outside subquiver is acyclic.

Even when the test fails, the support of every rigid module of the new quiver induces an acyclic subquiver. Suppose a simple directed cycle of length $r$ is supported. At each of its vertices choose a vector $e_i$ and a functional $\lambda_i$ with $\lambda_i(e_i)=1$. Replace every map $A_i$ around the cycle simultaneously by

$$A_i(t)=A_i+t e_{i+1}\lambda_i,$$

using indices modulo $r$. The coefficient of $t^r$ in the trace of the composite is $\operatorname{tr}(e_1\lambda_1)=1$, independently of all original maps. The trace is invariant under changes of bases, so this nonconstant polynomial on the representation space forbids a dense orbit. Rigidity gives an open dense orbit by the same differential argument, a contradiction. This works also for a loop.

**One boundary type.** For $h=1$ we have $Z_1=W_1$. Assume the collapsed quiver is acyclic. To decide whether a two-sign exceptional solution exists with restriction $W_1^t$ for some $t>0$, apply the two one-sign tests at $u_1$ on the two collapsed sides. The cut-vertex proof applies to the transformed rows because the collapsed sides are full exact extension-closed subcategories and the representing functors restrict to them. On success one may choose $t=1$. The time is polynomial in the input and the bit length of the supplied dimension vector. For Dynkin $S$ one may test all exceptional boundary types this way when their collapses are acyclic, since there are $O(|S|^2)$ positive roots. For $h=2$ the internal multiplicity is $|\chi(W_1,W_2)-\chi(W_2,W_1)|$ by invariance of the absolute skew entry in rank two. In particular mutually Hom-orthogonal rigid summands give two independent vertices.

### Simultaneous strict inequalities on transjective modules

**Theorem.** On any connected full subquiver of the hereditary presentation of $\mathcal H$, one can find a transjective exceptional module satisfying $F<0$ and $G<0$, or decide that none exists, in polynomial bit time. In finite type the test decides feasibility outright. In infinite type, if any preprojective has $G<0$ or any preinjective has $F<0$, the test also decides feasibility among all exceptional modules. The rows may overlap and the theorem requires no bound on the number or multiplicities of crossing arrows.

**Proof.** Test all indecomposables in Dynkin type. In infinite type let $d$ be the rank, $E_0$ the Euler matrix, $\Psi=-E_0^{-1}E_0^T$, and $s=4d^2+d$. Use $P_i,I_i$ for the projectives and injectives of the subquiver and $\sigma$ for its translation. The preprojective slice $b\ge0$ consists of the $d$ modules $U_{bi}=\sigma^{-b}P_i$. The columns of $\Psi^{-b}E_0^{-T}$ are their dimension vectors.

By the one-sign lemma and its dual there are representing modules $R,L$ on this subquiver such that for exceptional $U$,

$$F(U)<0\iff\operatorname{Hom}(U,R)\ne0,\qquad
G(U)<0\iff\operatorname{Hom}(L,U)\ne0.$$

In particular the total dimension of $L$ is computable from $G$ alone. Indeed $\operatorname{Hom}(L,I_i)\cong\operatorname{Ext}^1(I_i,Y)^*$, where the extension is ambient. Consequently

$$\ell=|L|=\sum_i\max(0,-G(I_i)).$$

The indices $b$ with some $G$-negative member form a final interval. Its first index $a$, when it exists, is exactly the least preprojective index among the indecomposable summands of $L$. Only preprojective summands of index $c\le b$ can map to $U_{bi}$ by separation and directedness. Conversely such a summand gives

$$\dim\operatorname{Hom}(\sigma^{-c}P_j,U_{bi})=(\Psi^{-(b-c)}[P_i])_j.$$

This is positive for some $i$ since the slice matrix is invertible and nonnegative. It is positive for **all** $i$ once $b\ge c+s$ by sincerity.

The indices with some $F$-negative member form an initial interval. Indeed if $U_{bi}$ maps nontrivially to a summand $V$ of $R$, then for every $0\le c\le b$ the derived translate $\sigma^c V$ is a nonzero module. This follows from separation and the levels of the preprojectives. Some $P_j$ maps nontrivially to that module, giving $F(U_{cj})<0$. The same argument gives an $F$-negative member in every slice if any regular $U$ has $F(U)<0$, since then $V$ cannot be preprojective.

If the final interval is empty, there is no preprojective solution. Otherwise test both inequalities on each member of slices $a,\ldots,a+s$. A solution at a later index would give some $F$-negative member at $a+s$, where all members are already $G$-negative. This proves completeness and also shows that a regular solution implies a preprojective one whenever $a$ exists. Apply the argument to the opposite quiver with the rows exchanged for the preinjective test. This proves all the assertions on feasibility.

**Bounded search for the first index.** Put $M=\Psi^{-1}$. The one-sign proof gives a uniform lower bound on every coordinate of $M^b[P_i]$ for $b\ge d$, namely $\lfloor(b-d)/(4d^2)\rfloor$. Indeed on the affine subdiagram every period of length at most $4d^2$ adds at least one to each coordinate, starting with nonnegative vectors. Adding arrows preserves the bound. In the block inverse for an added vertex the off-diagonal blocks inherit the bound at index $b-1$ since $J(0)=1$. For the new diagonal block $J$, use $J\ge vHu-z\ge zH_{ii}-z$ coefficientwise, where $i$ is an adjacent old vertex. Thus each vertex addition costs at most one index for $b\ge2$. There are at most $d$ additions. It follows that if the first index exists then

$$a\le U=d+4d^2(\ell+1).$$

A bit cutoff is needed even when the final interval is empty. Write $D=2+d+\|E_0\|_1+\|E_0^{-1}\|_1+\|M\|_1+\|M^{-1}\|_1+\ell$, with entrywise absolute sums, and $H=D^2(d-1)!(2D)^{d-1}$. For spectral radius $r$ of $M$, an existing first index satisfies $r^a\le H^d$. In affine type $r=1$. In wild type apply the earlier adjugate norm estimate to the summand $\sigma^{-a}P_j$ of $L$, whose total dimension is at most $\ell$. Thus if $a$ exists, the triangular power estimate for $0\le b\le 2a$ gives

$$\max_{ij}|(M^b)_{ij}|\le d H^{2d}(1+4UD)^d.\tag{T}$$

Test $b=0$ first. If the test is negative, double the positive trial index from $1$ until a slice has some $G$-negative member or a tested index reaches $U$. Before testing a newly squared power, if its maximum absolute entry exceeds (T), conclude that the interval is empty. Indeed an existing $a\ge1$ would give a first successful trial of index at most $2a$. After success, binary search between the last unsuccessful and first successful indices by the final-interval property. The tested indices and all partial exponents for binary powering are at most $2a$. After failure at index at least $U$ the interval is empty. The cutoff has polynomial bit length, so even the first power exceeding it costs polynomial bit time by one squaring. There are $O(1+\log U)$ trials and search comparisons. The last $s$ single iterations beyond $a$ add at most $s\log_2(1+D)$ bits to the maximum entry length, up to rounding. This proves polynomial bit complexity. [Slice-index estimates](#recovering-the-slice-index-in-polynomial-bit-time) · [Sincerity and representation](#one-strict-inequality-with-prescribed-support-and-the-bridge-test) $\square$

**Scope of the search.** If the transjective test fails but a regular solution exists, $L$ has no preprojective summand and $R$ has no preinjective summand. Only their regular summands can witness the two required Hom spaces by separation. In the [interval family](#the-necessary-support-can-be-arbitrarily-large) the unique solution and both factors in every Schofield decomposition of it are regular in the full perpendicular category. Indeed all their classes are supported on the interior vertices, so all translates in both directions are nonnegative by the two invariant cones. Thus even the two factors may both lie outside the full quiver's transjective lists.

### Solutions outside the components of both representing modules

Take the path $0\to1\to2\to3$ with each edge doubled and with three additional arrows $0\to3$. Realize this quiver as $\mathcal H$ by replacing the two outer bundles in the ambient quiver by $0\xrightarrow{2}x\to1$ and $2\to y\xrightarrow{2}3$. Use the nonadjacent simples $X=S_x$ and $Y=S_y$. The two cones of the [weighted path example](#example-exercising-both-branches) give their regularity. In fact the cone proof works for any number of interior vertices and all positive path multiplicities. Contraction gives

$$F(k)=2k_0-k_1,\qquad G(k)=2k_3-k_2.$$

Evaluation at the projectives and injectives as in the transjective test gives $R=S_1$ and $L=S_2$. The same cones in $\mathcal H$ give regularity of both simples. Hence every solution is regular by separation. We show that the regular components of $L,R$ contain no solution.

Write $E_0$ for the contracted Euler matrix and $\Psi=-E_0^{-1}E_0^T$. For $v=(0,a,b,0)^T$ multiplication gives

$$\chi(v,\Psi^2v)=9a^2+34ab+9b^2.$$

In particular each simple has second-translate pairing nine. For a quasi-simple exceptional $W$ the quasi-length $l$ Euler norm is $1-\sum_{j=2}^l\chi(W,\sigma^jW)$ with every summand nonnegative by the [wing calculation](#removing-a-wing-of-a-nonsimple-regular-endpoint). Thus the only exceptional modules in these two components are translates of the two mouth simples. For $w=\Psi v$ with $v\ge0$, $v_0\ge v_3$, the cone calculation gives $w_3\ge2v_0$ and $w_0=2w_1+3w_3-v_0\ge 2w_1$. Every strictly positive translate of either simple therefore has $F\ge0$. By reversal every strictly negative translate has $G\ge0$. At translate zero one row vanishes on each simple.

The exceptional classes $(0,j,j+1,0)^T$ and $(0,j+1,j,0)^T$ for $j\ge1$ come from the two-arrow edge by extension by zero. They satisfy both strict inequalities. The two classes at $j=1$ are precisely the minimum solutions. Indeed both interior coordinates must be positive. At size at most three any nonzero outer coordinate would violate the inequality on that side, and $(0,1,1,0)^T$ has norm zero. Moreover the displayed classes give solutions in infinitely many regular components. Their second-translate pairings are $52j^2+52j+9$. Each is quasi-simple, since the quasi-top of any exceptional of length at least two satisfies $\operatorname{Hom}(W,\sigma^2W)=0$, and in rank four a length-two exceptional has class $(I+\Psi)[W]$. More directly, the dimensions in any decomposition as a sum of consecutive mouth translates must all vanish at $0,3$. But for $a,b\ge0$ with $a+b>0$, the zeroth coordinate of $\Psi(0,a,b,0)^T$ is $6a+18b>0$. Thus no two consecutive terms are possible. Mouth terms in a common regular component are translates, so the distinct second-translate pairings for distinct $j$ distinguish components.

### A solution requiring the full support and regular type

**Proposition.** Even allowing all full subquivers, extension by zero of transjective solutions misses some feasible two-sign instances.

**Proof.** Use the six core vertices of [the minimum with both end projections negative](#both-end-projections-can-be-negative). Take the ambient arrows

$$0\to x\to1,\quad 2\xrightarrow{2}1,\quad 0\to4,\quad 3\to y\to4,\quad 3\xrightarrow{2}5.$$

The ambient rank is eight. Both this quiver and the contraction at $X=S_x,Y=S_y$ are wild, as witnessed by negative Euler norm on their all-ones vectors. The contracted arrows are $0\to1$, $2\xrightarrow{2}1$, $0\to4$, $3\to4$ and $3\xrightarrow{2}5$. The rows are $F(k)=k_0-k_1$ and $G(k)=k_4-k_3$. By evaluation on the projectives and injectives the two representing modules have classes

$$[R]=(0,1,2,0,0,0)^T,\qquad [L]=(0,0,0,1,0,2)^T.$$

The two maps $2\to1$ in $R$ are independent functionals because $\operatorname{Hom}(S_2,R)=0$ by $F(S_2)=0$. Dually the two maps $3\to5$ in $L$ span the plane because $\operatorname{Hom}(L,S_5)=0$ by $G(S_5)=0$. In particular both modules are indecomposable.

Here is one regularity check for both ranks. For rank $d=6$ use the contracted Coxeter matrix $M$ and $v_0=[R]$. For $d=8$ use the ambient Coxeter matrix $M$ and $v_0=e_x$, appending $x,y$ to the numerical ordering. Let $J$ interchange $0,4$, $1,3$ and $2,5$, and also $x,y$ when present. Reversal gives $JMJ=M^{-1}$. In both ranks $M^2Jv_0=v_0$ and $M^{-1}v_0=e_0+e_4$. Hence $v_{-2-j}=Jv_j$ for $v_j=M^jv_0$. It suffices to check the forward sequence.

In both ranks the characteristic polynomial is

$$z^d-5z^{d-1}+4\sum_{i=2}^{d-2}z^i-5z+1.$$

Direct multiplication gives the following initial checks. Entries of each list are successive minima over all coordinates, with $c$ as indicated.

| $d$ | $c$ | $\min v_j$, $0\le j\le c$ | $\min(v_j-3v_{j-1})$, $c<j<c+d$ |
|---|---|---|---|
| 6 | 3 | $0,0,0,6$ | $0,9,48,199,711$ |
| 8 | 4 | $0,0,0,0,6$ | $0,0,0,9,48,199,768$ |

If the $d$ consecutive columns starting at $j\ge c$ satisfy these growth inequalities, the polynomial gives

$$v_{j+d}=5v_{j+d-1}-4\sum_{i=2}^{d-2}v_{j+i}+5v_{j+1}-v_j\ \ge\ 3v_{j+d-1}.$$

Indeed the sum is bounded by $v_{j+d-1}\sum_{i\ge1}3^{-i}=v_{j+d-1}/2$, and $5v_{j+1}-v_j\ge0$. Induction proves nonnegativity for every forward iterate. Reversal now proves that $X,Y$ are regular in the ambient quiver and $L,R$ regular in the contraction. Consequently every exceptional solution is regular in the contraction by the two representing Hom spaces and separation.

Both signs force $k_1,k_3>0$. Connected support forces $k_0,k_4>0$ since the only joining arrow is $0\to4$. If $k_2=0$, a complement of the image of $0\to1$ splits off at $1$ because $k_1>k_0$. If $k_5=0$, the nonzero kernel of $3\to4$ splits off at $3$. Thus every solution is sincere. The core construction above gives the minimum $(1,4,2,4,1,2)^T$ by its explicit maps and the lower bound of seven dimensions on each half. This proves the assertion. $\square$

### Active supports and several crossing arrows

Use the two rows $F,G$ on $\mathcal H$ and their restrictions to full subquivers as in the one-sign lemma. Call a vertex **active for $F$** in a specified subquiver if it belongs to the support of an exceptional module $W$ there with $F(W)<0$. Use the same definition for $G$. The one-sign lemma computes these sets by taking unions of the supports in its polynomial lists.

**Boundary lemma.** The active set for $F$ is successor closed. Every inactive vertex adjacent to it has strictly positive $F$-coefficient. Dually, the active set for $G$ is predecessor closed, with strictly positive $G$-coefficients at adjacent inactive vertices.

**Proof.** Work in a connected component containing an inactive vertex. In infinite type every indecomposable summand of the representing module $R$ in the one-sign lemma is preprojective of index less than $4d^2+d$. Indeed any other summand would receive a nonzero map from a sincere member of the last slice, which would then be $F$-negative. Hence every indecomposable $V$ with $\operatorname{Ext}^1(X,V)\ne0$ is preprojective by separation, since it maps nontrivially to $R$. In finite type all indecomposables are exceptional. Thus in both cases such a $V$ is exceptional and $F(V)<0$ by the exceptional-pair dichotomy.

If an arrow goes from an active vertex $i$ to an inactive vertex $r$, take a negative witness $W$ at $i$ and extend it by a one-dimensional space at $r$, with just the chosen incident arrow nonzero. The result is indecomposable. Restriction away from $r$ is indecomposable and the nonzero arrow prevents a summand supported just at $r$. This module surjects onto $W$, so its first extension space from $X$ surjects onto the nonzero space for $W$. This contradicts inactivity. Thus an edge between the two sets points into the active set. On such an edge extend $W$ by the same construction with the arrow pointing into $W$. If $F_r\le0$ the resulting indecomposable has strictly negative $F$, hence nonzero first extension space from $X$, again impossible. Duality proves the assertions for $G$. $\square$

### Transjective bounds and transport on a side with an inactive mark

Partition the vertices as $A,S,D$ with $S$ independent, no edges between $A,D$, and $G|_A=F|_D=0$. Let $K$ be an exceptional solution and let $U$ be its restriction to $A\cup S$. The following arguments apply in each connected component $Q$ of that side which contains both a negative summand of $U$ and an inactive mark for $F$. Inactivity refers to the full component, including witnesses meeting several marks. For a connected side with two marks this includes the case in which all negative witnesses meeting the separator use only the first mark. The dual statements apply on the other side with $G$. The support boundary lemma uses only the two Euler rows and the hereditary inclusions.

**Transjective bounds.** Write $d=|Q|$, $s=4d^2+d$ and $\sigma$ for translation in $Q$. The restriction is rigid. In finite type all its summands come from the Dynkin list. In infinite type the following statements hold.

* Every $F$-negative summand has the form $\sigma^{-a}P_i$ with $0\le a<s$.
* Every preprojective summand has level $b<2s$, and every preinjective summand has level $b<s$.
* Every $F$-positive summand is injective in $Q$. All regular summands have value zero.

**Proof.** For the first assertion use the proof of the boundary lemma. Every summand of the representing module is preprojective of level less than $s$, and every negative summand maps nontrivially to one of them. Fix any negative summand $E=\sigma^{-a}P_i$. By rigidity and Auslander–Reiten duality, a summand $N$ other than a preprojective of level at most $a$ satisfies

$$0=\dim\operatorname{Ext}^1(N,E)=\dim\operatorname{Hom}(P_i,\sigma^{a+1}N)=(\dim\sigma^{a+1}N)_i.$$

Here $\sigma^{a+1}N$ is a module, possibly projective. We have translated both arguments of $\operatorname{Hom}(E,\sigma N)$ in the derived category. For $N=\sigma^{-b}P_j$ with $b>a$, sincerity implies $b-a-1<s$. For $N=\sigma^b I_j$ the dual sincerity bound implies $b+a+1<s$. This proves both list bounds. The same zero-coordinate test holds for every negative summand at once, using its own $a,i$. [Sincerity](#one-strict-inequality-with-prescribed-support-and-the-bridge-test)

For $F(N)=p>0$, the exceptional pair $(X,N)$ gives an evaluation $X^p\to N$ which is mono or epi in the ambient category. A monomorphism would make the nonzero $\operatorname{Ext}^1(X^p,E)$ a quotient of $\operatorname{Ext}^1(N,E)=0$ by heredity. Thus evaluation is epic. For every $V$ on $Q$, $\operatorname{Ext}^1(V,X)=0$ by perpendicularity, so $\operatorname{Ext}^1(V,N)=0$ by heredity. This proves injectivity. This argument only needs a compatible negative summand $E$ and applies regardless of which marks $N$ meets. $\square$

**A common smaller category.** Choose the distinct preprojective types $E_j=\sigma^{-b_j}P_{i_j}$ present in the restriction to $Q$, together with their positive multiplicities $r_j$. Require a rigid sum, including a negative summand. Put

$$p=\max_j b_j,\qquad Z_j=\sigma^{p-b_j}I_{i_j},\qquad Z=\bigoplus_j Z_j^{r_j},\qquad J_v=\sigma^p I_v.$$

The following describes the remaining data of the side exactly for this choice. Use the derived translation $\sigma^{p+1}$. It sends $E_j$ to $Z_j[-1]$, since crossing a projective gives the corresponding injective shifted by $-1$. It sends the sum of all remaining terms to a module $N'$ which is a sum of regulars and preinjectives in $Q$. Thus the translated object is $Z[-1]\oplus N'$. The allowed $N'$ satisfy

$$N'\in{}^\perp Z,\qquad \operatorname{Ext}^1(N',N')=0,$$

and each preinjective summand in $Q$ must have level at least $p+1$. Indeed $\operatorname{Ext}^1(N,E_j)$ becomes $\operatorname{Hom}(N',Z_j)$ and $\operatorname{Ext}^2(N,E_j)$ becomes $\operatorname{Ext}^1(N',Z_j)$, where $N$ denotes the untranslated remaining sum. The condition $\operatorname{Ext}^1(E_j,N)=0$ becomes automatic by heredity. Conversely these conditions give a rigid side restriction with exactly the chosen preprojectives by applying $\sigma^{-(p+1)}$. Its $F$-value is

$$\sum_j r_jF(E_j)+F\Psi^{-(p+1)}[N'],\qquad \Psi=-E_Q^{-1}E_Q^T,$$

where $E_Q$ is the Euler matrix of $Q$. The sign requirement on the whole side is imposed after summing over its components.

The $Z_j$ are a rigid sequence after ordering, since the $E_j$ are rigid and all their shifts agree. Thus ${}^\perp Z$ is hereditary of rank $d-\#\{j\}$. In particular, for each $j$ with $b_j=p$ we have $Z_j=I_{i_j}$, and $N'_{i_j}=0$. This allows deleting these vertices before testing the other perpendicular conditions. Module types in the conditions on $N'$ refer throughout to their images in $Q$. [Perpendicular categories](../papers/hubery-krause-1310.1907/main.tex#L1397)

**Boundary maps for this choice.** For every marked vertex $v$ in $Q$ the space needed at the gluing step is naturally

$$\operatorname{Hom}(J_v,Z)\oplus\operatorname{Ext}^1(J_v,N').$$

Indeed evaluation at $v$ is $\operatorname{Hom}(P_v,-)$, and $P_v$ translates to $J_v[-1]$. The endomorphism algebra of this side component consists of triples $(p_Z,p_N,\xi)$ with $p_Z\in\operatorname{End}Z$, $p_N\in\operatorname{End}N'$ and $\xi\in\operatorname{Ext}^1(Z,N')$. These are the two diagonal blocks and the block from $Z[-1]$ to $N'$. The other block vanishes by negative degree. The action on the marked space is

$$(h,\eta)\longmapsto(p_Z h,\ (p_N)_*\eta+h^*\xi).$$

The last term is pullback along $h:J_v\to Z$ and follows by composing in the derived category. Thus for fixed choices one can test the gluing sequence using the smaller-category module $N'$, its embedding in $Q$, the modules $J_v,Z$ and these composition maps. On the opposite side one dualizes the resulting spaces and maps. This retains all terms of the difference map, including maps between the two parts of the side restriction. [Gluing sequence](#marked-sets-and-larger-separators)

The lists of transjective types have $O(d^3)$ entries, and all level bounds and translations here involve $O(d^2)$ Coxeter steps. The classes of those types and the matrices transporting classes have polynomial bit length by path counting and the power bound in the one-sign lemma. The choice of a subset with multiplicities and the feasibility conditions on the remaining regular modules are additional data for the reduction.

### Optimizing fillings of a fixed exterior module

Use a full subquiver with an exceptional module $V$ on the exterior. The other vertices form disjoint connected blocks. All arrows between a given block and the exterior go one way on $\operatorname{supp} V$. We seek exceptional modules restricting to $V^t$ on the exterior for some $t>0$. Suppose $F(V)<0$ and $F$ vanishes on the blocks. The second row $G$ may have arbitrary integral coefficients.

**Theorem.** For Dynkin blocks the minimum of $G(K)/t$ is attained at $t=1$ and can be computed in polynomial bit time, together with an attaining dimension vector. The arithmetic cost of optimizing a block of rank $d$ after forming the attachment counts is $O(d^3)$ in type A and $O(d^4)$ in type D. Types E have bounded rank. The algorithm permits binary attachment counts and arbitrarily oriented Dynkin trees.

**Additivity.** Collapse $V$ to a mark $u$. For block $B$ let $r_i$ count the arrows between $i\in B$ and the mark, weighting each original crossing by the dimension of $V$ at its exterior endpoint. For a source mark dualize that block and its attachment, keeping the same dimension vectors. Write $g$ for the restriction of $G$ to $B$. Define $\mathcal X_B(r)$ by requiring $(x,1)$ to be an exceptional dimension vector on the block with the attached sink. Zero belongs to this set. The optimum is

$$G(V)+\sum_B\min_{x\in\mathcal X_B(r)}gx.$$

Indeed, at $t=1$ restriction to each block plus mark gives a rigid module. Every summand must meet the mark since otherwise it would split off globally. Thus each restriction is exceptional. Conversely the exceptional choices glue by identifying the lines. Their endomorphisms agree on the common scalar, and the Euler norm is the sum of their norms less the number of repeated copies of the mark, hence one. For any proposed strict improvement on the displayed value, subtract that value times the mark coordinate from the total objective and apply the marked-set lemma. It would give a strict improvement at $t=1$. This proves the assertion once the block minima exist. The same proof works for infima in extended real numbers. [Collapse](#collapsing-a-prescribed-boundary-category) · [Marked-set lemma](#marked-sets-and-larger-separators)

**Block formula.** Let $E$ be the Euler matrix of the block. For each wide subcategory generated by an exceptional sequence, let $P$ be the matrix of the dimension columns of its simple objects in exceptional order. Include the zero category with value zero. Then

$$\mathcal X_B(r)=\{P(P^TEP)^{-1}P^Tr\}.\tag{W}$$

Here $r$ is a column. This description works for any acyclic block. A choice of arrow maps from a representation $U$ of $B$ to the marked line amounts to a map $\phi:U\to I$, where $I=\bigoplus I_i^{r_i}$ and $I_i$ is the injective at $i$. The resulting representation is exceptional exactly when $U$ is rigid and

$$\operatorname{End}(U)\longrightarrow\operatorname{Hom}(U,I),\qquad f\longmapsto\phi f$$

is an isomorphism of vector spaces. To see this, restriction kills self-extensions of $U$ for any exceptional filling. Once $U$ is rigid the remaining map in the endomorphism complex is $(f,c)\mapsto c\phi-\phi f$ on $\operatorname{End}(U)\oplus\mathbf k$. Its image is the image of the displayed map, and its kernel consists of scalars precisely when the displayed map is injective.

Take the wide closure of the distinct summands of $U$. Their classes form a basis in this category. Restricting the displayed isomorphism to maps out of each summand $U_j$, using the projection idempotent on the right, gives $\chi(U_j,U)=\dim\operatorname{Hom}(U_j,I)=[U_j]^Tr$. Therefore $[U]=Pz$ with $P^TEPz=P^Tr$. Conversely the functor $\operatorname{Hom}(-,I)$ restricted to any of these wide categories is represented there by the injective $U$ with socle multiplicities $P^Tr$. Indeed the functor is the sum of dual vertex evaluations with multiplicities $r_i$, and each evaluation decomposes naturally as in the collapse proof. The representing map $\phi:U\to I$ gives the required isomorphism. The wide category is full and extension closed, so its injective is rigid in the original category too. This proves (W).

**Reflection form in finite type.** Put $C=E+E^T$, let $c$ be the product of the simple reflections in a topological order, and let $\ell$ denote minimum length in all reflections. The interval $[1,c]$ is defined by $\ell(w)+\ell(w^{-1}c)=\ell(c)$. Then

$$\mathcal X_B(r)=\{(1-w)C^{-1}r:w\in[1,c]\}.\tag{N}$$

In fact take $w$ to be the product of the reflections in the columns of $P$ in their indicated order. Applying the rightmost reflection first, the coefficient subtracted along $P_j$ from an initial vector $z$ is $P_j^TCz$ less the contributions from the already processed columns $P_i$ with $i>j$. For those columns $P_j^TCP_i=P_j^TEP_i$ by exceptionality. The triangular substitution gives $(1-w)z=P(P^TEP)^{-1}P^TCz$. The products run through precisely $[1,c]$ by the exceptional-sequence correspondence of Hubery–Krause. For a sequence generating a given wide category, replacing the sequence with that category's simple basis preserves the product, also clear from the triangular identity by change of basis. [Exceptional sequences and noncrossing partitions](../papers/hubery-krause-1310.1907/main.tex#L858) · [Subcategories](../papers/hubery-krause-1310.1907/main.tex#L1397)

Thus with $\mu=C^{-1}r$ we maximize $gw\mu$. The following interval algorithm handles the two families of unbounded rank.

**A disk recurrence.** Write $\gamma=(1\cdots m)$. The permutations $\beta$ with

$$\#\beta+\#(\beta^{-1}\gamma)=m+1$$

are precisely the permutations cycling the blocks of an ordinary noncrossing partition in circular order. Here $\#$ counts cycles including fixed points. Indeed transposition length is $m-\#$, so equality means $\beta$ can be obtained from $\gamma$ by successive cycle splits by transpositions. Each split cuts a cyclically ordered list into two complementary intervals of that list, preserving noncrossing and circular order. Conversely split off the gaps of the block containing 1, then recurse on those gaps. The triangle inequality gives $\le m+1$ in general.

For weights $d_{ij}$ maximize $\sum_i d_{i,\beta(i)}$. Let $D[l,r]$ optimize on the half-open interval $[l,r)$, with $D[l,l]=0$. Let $A[l,j]$ optimize the increasing chain in the block from $l$ to $j$, including the intervening gap partitions and leaving the closing edge open. With $A[l,l]=0$ the recurrences are

$$\begin{aligned}
A[l,j]&=\max_{l\le i<j}\big(A[l,i]+D[i+1,j]+d_{ij}\big)\qquad(j>l),\\
D[l,r]&=\max_{l\le j<r}\big(A[l,j]+d_{jl}+D[j+1,r]\big)\qquad(r>l).
\end{aligned}$$

The first maximization chooses the member before $j$ and the second chooses the last member of the block containing $l$. Noncrossing makes the gaps independent. Processing $l$ downwards and $j$ upwards and saving the maximizing choices gives an optimizer in $O(m^3)$ operations and $O(m^2)$ storage.

**Type A.** Use simple roots $e_i-e_{i+1}$ on $d+1$ axes. The reflections exchange adjacent axes. Their product in any order is a long cycle, since each of the tree edges joins two previously separate components and merges their two cycles. Label the axes in that cyclic order. In Euclidean coordinates let $u$ represent $\mu$ and let $v$ represent the linear functional $g$ by dot product. Then $gw\mu=\sum_i u_i v_{\beta(i)}$. Apply the disk recurrence with $m=d+1$ and $d_{ij}=u_i v_j$.

**Type D.** Use the $d-1$ differences $e_i-e_{i+1}$ and the extra root $e_{d-1}+e_d$. The group consists of signed permutations with an even number of sign changes. An underlying permutation cycle is positive if its signs multiply to $+1$, negative otherwise. Each positive cycle contributes one fixed dimension. Carter's length formula gives $\ell(w)=d-\#\text{positive cycles}$. The Coxeter element $c$ is a negative cycle on $m=d-1$ axes and a negative singleton $f$. To see the cycle structure, rotate the reflection product by conjugation until the extra reflection is last. The preceding reflections form a long cycle on $d$ axes with the two final axes adjacent in that cycle, since $d$ is a leaf of the path of transpositions. The last signed transposition splits off a singleton, giving one negative sign in each cycle. Conjugation preserves the signed cycle types. [Carter's lemma](../papers/hubery-krause-1310.1907/main.tex#L698)

Choose signed axes so that $c$ has underlying permutation $\gamma=(1\cdots m)$ fixing $f$ and negative signs exactly at $m,f$. Write $w(e_i)=s_i e_{\pi(i)}$. Delete $f$ from the cycles of $\pi$ to obtain $\beta$ on $m$ letters. Put $\delta=\beta^{-1}\gamma$ on those letters.

* When $\pi$ fixes $f$, the underlying cycle counts of $w,w^{-1}c$ sum to $\#\beta+\#\delta+2$. The signs at $f$ for the two elements are opposite, and each element has an even number of negative cycles. The interval condition requires a total of $d$ positive cycles. It forces disk equality $\#\beta+\#\delta=m+1$ and exactly one negative outer cycle across the two elements.
* Otherwise $\pi=\beta(i\ f)$, extending $\beta$ to fix $f$, and the complementary permutation is $(i\ f)\delta$. Thus $f$ is inserted in the cycles of $i$ on each side. The counts sum to $\#\beta+\#\delta$. The interval condition forces disk equality and every cycle positive.

In the first case rotate the signed outer axes by a power of $c$ to put $m$ in the unique negative outer cycle. In the second put the insertion after $m$. There are $m$ choices of starting axis up to negating all axes. In either case, for each choice $s_f=\epsilon\in\{1,-1\}$ the signs must be $s_m=\epsilon$ and $s_i=1$ for $i<m$. These signs work by direct multiplication. In the fixed case the negative outer cycle is on the $w$ side for $\epsilon=-1$ and on the complementary side for $\epsilon=1$. In the inserted case both cycles involving $f$ are positive.

For uniqueness, the bipartite incidence graph on the cycles of $\beta$ and $\delta$ with one edge $i$ joining the two cycles containing $i$ is connected since $\beta\delta=\gamma$ is transitive. Disk equality makes it a tree. The sign products on its vertices specify the products of incident edge signs, with $s_f$ and the signs of $c$ already known. Indeed the product for a cycle of $\pi^{-1}\gamma$ uses the $c$-signs and the $s_i$ on that same cycle, since its indices merely permute. The insertion adds $s_f$ only on the two affected cycles. Leaf elimination gives uniqueness.

In Euclidean coordinates the rows $i<m$ in the disk recurrence have costs $u_i v_j$. If $f$ is fixed, the last row has costs $\epsilon u_m v_j$ and add the constant $\epsilon u_f v_f$. If $f$ is inserted, use $\epsilon u_f v_j$ and add $\epsilon u_m v_f$. Every resulting choice belongs to $[1,c]$ by the cycle counts. The $4m$ disk runs thus optimize over the whole interval.

**Complexity and verification.** The Euclidean coordinates are obtained by solving for the simple-root pairings $r$ and $g^T$. Type A allows a common shift of the coordinates of either vector since the objective uses $1-w$. Successive differences suffice, and in type D the extra sum equation introduces at most a denominator two. After multiplying both vectors by two the disk calculation is integral. All scores are sums of at most $d+1$ products of coordinates bounded by twice the input absolute sums. Inverting the simple-root coordinates of $(1-w)\mu$ gives the minimizing vector. In type E one can enumerate the finite interval by starting at $c$ and left multiplying by reflections decreasing length by one. Such moves remain in the interval by conjugacy of reflections and the length triangle inequality, and every prefix can be reached by deleting its suffix through conjugated left reflections. The rank and group size are absolutely bounded. This proves the polynomial bit bound. $\square$

The implementation returns the minimum and a realizing dimension vector. The checker tests all signed interval elements in four orientations at each of ranks four through six by taking each of their images of a vector with distinct positive coordinates as a maximizing objective. It also compares the interval algorithm with reflection descent through rank seven and checks the exceptional interval sizes $833,4160,25080$. [Optimizer](checks/p11_dynkin.py) · [Checker](checks/p11_dynkin_check.py)

### Dynkin blocks with both directions of attachment

Allow the mark $u$ of dimension one to send $l_i$ arrows to $i$ and receive $r_i$ arrows from $i$, with $l,r$ nonnegative integral columns. Keep the preceding notation $E,C,c$ and write $\lambda=C^{-1}l,\ \mu=C^{-1}r$. For a Dynkin block the set of dimension vectors $x$ admitting an exceptional filling $(x,1)$ is precisely

$$\boxed{\ x=(1-a^{-1})\lambda+(1-b)\mu,\qquad
  abd=c,\quad \ell(a)+\ell(b)+\ell(d)=\ell(c),\quad l^T(1-ab)\mu=0.\ }\tag{M}$$

Here $a,b,d$ are Weyl group elements. For a fixed exterior module and several blocks, the previous additivity and marked-dimension argument applies with these sets. If the collapse creates directed cycles, apply the marked-dimension lemma on the support of the given rigid solution, which induces an acyclic subquiver by the cycle argument. The arithmetic bounds for optimizing $gx$ are the same as for one-way attachments. [Cycle argument](#collapsing-a-prescribed-boundary-category)

**Necessity.** Write $U$ for the block restriction. It is rigid. Encode the incoming and outgoing arrow maps as $\psi:P\to U,\ \phi:U\to I$ for $P=\bigoplus P_i^{l_i}$ and $I=\bigoplus I_i^{r_i}$. As in the one-way proof the endomorphism differential gives an isomorphism

$$\operatorname{End}(U)\longrightarrow\operatorname{Hom}(P,U)\oplus\operatorname{Hom}(U,I),\qquad h\longmapsto(h\psi,\phi h).$$

Indeed, after allowing variations of the block bases, rigidity on the block reduces the differential to the crossing arrows. The change of basis at $u$ acts there by a scalar already supplied by a scalar endomorphism of $U$, with the signs of the two sets of arrows opposite. Surjectivity follows from rigidity of the filling. The kernel with the basis at $u$ held fixed is zero by the scalar endomorphism condition.

Take the preimage $e$ of $(\psi,0)$. Injectivity gives $e^2=e$ and $eh(1-e)=0$ for all $h$. Thus $U=L\oplus R$ with $L=eU,\ R=(1-e)U$, and $\operatorname{Hom}(R,L)=0$. In particular the two parts have disjoint summand types. The diagonal blocks of the isomorphism identify $\operatorname{End}(L)$ with $\operatorname{Hom}(P,L)$ and $\operatorname{End}(R)$ with $\operatorname{Hom}(R,I)$. Indeed $\psi$ lands in $L$ and $\phi$ kills $L$, so the remaining block $\operatorname{Hom}(L,R)$ only maps to $\operatorname{Hom}(P,R)\oplus\operatorname{Hom}(L,I)$.

List the distinct summands in exceptional order with those of $L$ first, followed by those of $R$. Let $a,b$ be the respective products of reflections. Their concatenation extends to a complete exceptional sequence, giving the length equality. The two diagonal isomorphisms give the two terms of (M) by (W) and (N). Dualizing the incoming block reverses its exceptional order and gives $a^{-1}$.

Let $Q$ be the matrix of simple columns of the wide closure of the concatenated sequence. In that basis the Euler matrix is $E_Q=Q^TEQ$. The attachment counts become $Q^Tl,Q^Tr$. The number of paths leaving the mark and making their first return to it is

$$l^T Q E_Q^{-1} Q^Tr=l^T(1-ab)\mu,$$

by path counting and the triangular reflection identity. Every vertex of the collapsed block is supported, since the summands of $U$ span its lattice. A return would therefore contradict rigidity by the cycle argument.

**Sufficiency.** Choose reduced reflection words for $a,b,d$. The exceptional-sequence correspondence realizes the first two parts as an exceptional sequence $(\mathcal L,\mathcal R)$ on the block. Use its wide closure with simple columns $Q$. The two parts together are complete in this category. Collapse it with the mark as above. The path-count equation of (M) makes the resulting quiver acyclic, so the exceptional sequence extends there by one term. Move this new term by exceptional mutation to obtain $(\mathcal L,K,\mathcal R)$, preserving the indicated terms in the two lists. The mark dimension of $K$ is one. Indeed the other terms vanish at the mark and span the block lattice, and the complete sequence gives a unimodular basis. [Exceptional completion and mutation](../papers/hubery-krause-1310.1907/main.tex#L854)

Return to the original quiver by the full exact extension-closed embedding. Write $x$ for the class of the block restriction of $K$. For $P_L,P_R$ the matrices of columns in the two lists, we have $P_R^TEP_L=0$ and

$$x^TEP_L=l^TP_L,\qquad P_R^TEx=P_R^Tr$$

by the exceptional order around $K$. Since $x$ lies in the span of the two lists, the equations uniquely specify its components there. Solving gives $P_L(P_L^TE^TP_L)^{-1}P_L^Tl$ and $P_R(P_R^TEP_R)^{-1}P_R^Tr$, exactly (M). Empty lists contribute zero. The same argument in arbitrary acyclic type gives the two triangular formulas and the return test in $Q$ coordinates without requiring an inverse of the symmetric form.

**Optimization.** Use Euclidean vectors for the weights $\lambda,\mu$ and the functional $g$, writing $v$ for the vector of $g$. Since $ab=cd^{-1}$, first maximizing $\langle\mu,d c^{-1}\lambda\rangle$ minimizes the nonnegative return count, whose minimum is zero by $a=b=1$. Then maximize

$$\langle\lambda,a v\rangle+\langle v,b\mu\rangle.$$

Both objectives are sums of costs of individual signed permutation edges in the classical types. The additive constants from the weight coordinates are independent of the factorization. The inverse map to simple-root coordinates recovers $x$.

**Three factors on a disk.** For a cycle $\gamma=(1\cdots m)$ use a disk in cyclic order $(i,0),(i,1),(i,2)$ for $i=1,\ldots,m$. Allow only monochromatic blocks. Denote the long cycle of all $3m$ letters by $\widehat\gamma$ and the permutation formed by the blocks by $w$. Write its three color permutations as $a,b,d$. The complement $w^{-1}\widehat\gamma$ advances the color by one, and its third power on color zero is $a^{-1}\gamma d^{-1}b^{-1}$. Thus the complement has at most $m$ cycles, and disk equality gives $\#w\ge2m+1$. Equality is equivalent to $abd=\gamma$ and length additivity. Indeed equality gives $m$ three-cycles and total transposition length $3m-(2m+1)=m-1$. Conversely these two factorization conditions give $m$ three-cycles and $\#w=2m+1$, hence disk equality. The identity factors followed by $\gamma$ attain the bound.

Use the disk recurrence, restricting each edge to endpoints of the same color and counting one block for each closing edge. Optimize lexicographically for fewest blocks, least return count and least $gx$. This proves the cubic arithmetic bound in type A.

**Reduction from type D.** On $n$ axes the negative singleton $f$ of $c$ must occur in some reflection of the concatenated reduced words. Rotate the factors up to twice using

$$(a,b,d)\longmapsto(b,d,c^{-1}ac)$$

so a factor containing such a reflection comes first. Conjugation by $c$ preserves the property of touching $f$. Slide the reflection $t$ to the front inside its factor via $st=t(tst)$. Enumerate the three rotations and $2(n-1)$ signed transpositions $t$ touching $f$. For each choice the remaining product $tc$ is a single positive signed $n$-cycle, since $t$ joins the two negative cycles. Its reflection length is $n-1$. Every reflection in a reduced word for $tc$ fixes its fixed line. Indeed the moved space lies in the span of the $n-1$ roots in the word by expanding the product, and equality follows by dimension. Take as axes the successive images of one coordinate vector under $tc$. In this basis $tc$ is an ordinary long cycle and its fixed line is the all-ones line. The reflections fixing this line are ordinary transpositions. Thus the three remaining factors are exactly the length-additive disk factorizations of $tc$. Prepending $t$ gives the required length equality since $\ell(c)=n$. Undo the rotations to recover the original three factors.

Left multiplication by $t$, conjugation by $c$, and the signed change of axes all preserve the separate edge-cost form of each objective. Apply the tripled-disk algorithm in each run, then compare the optima across runs. The least return count across runs is zero. This gives $O(n^4)$ arithmetic operations. In types E enumerate $a\le w\le c$ in absolute order in the fixed finite group, with $b=a^{-1}w$. This finishes the proof. $\square$

The implementation `optimum_mixed(euler, r_in, r_out, g)` uses twice the Euclidean weights to keep integral costs. To prioritize an integral objective, scale it by one more than twice an upper bound on the absolute value of the lower-priority score. The bound for a scalar product is the sum of absolute source values times the maximum absolute target value. Two such scalings suffice, preserving polynomial bit size. For types D₄ and D₅ the checker compares the returned value and vector with complete enumeration of 336 and 2,079 length-additive factorizations per orientation, respectively. [Implementation](checks/p11_dynkin.py) · [Checker](checks/p11_dynkin_check.py)

### Exterior and support choices in the two-sign test

**Fixed exterior.** Let the full subquiver on a set $B$ have $F|_B=0$. On its complement fix an exceptional module $V$ with $F(V)<0$. Require the restriction of the solution to the complement to be a positive number of copies of $V$. Collapse $V$ to a mark $u$, keeping the rows given by the boundary-category theorem.

If the collapse is acyclic, the original two-sign test with this requirement takes polynomial bit time. Apply the one-sign lemma for $G$ in the component of $u$, requiring positive dimension at $u$. Indeed that coordinate is the multiplicity of $V$, so its positivity supplies the other strict sign. The collapsed category is full, exact and extension closed in the original ambient hereditary category. In particular the representing-functor argument for the inherited Euler row applies to its projectives and injectives. The cut-vertex lemma gives a solution of multiplicity one on success. All input counts in this reduction have bit lengths polynomial in the original input and the bit length of $[V]$. [One-sign lemma](#one-strict-inequality-with-prescribed-support-and-the-bridge-test) · [Boundary collapse](#collapsing-a-prescribed-boundary-category)

A cyclic collapse has the following exact support test. Keep $u$ and choose an induced acyclic subquiver of the collapse containing $u$. Run the preceding test there. Extension by zero preserves both signs and exceptionality. Every feasible support occurs among the choices by the cycle lemma. It suffices to take maximal such subquivers, since zeros are allowed on the additional vertices. When all components of $B$ are Dynkin, (M) eliminates this support choice in polynomial time even for arbitrary weights in the objective. In that case the optimum over multiplicities is given by additivity, since a proposed improvement lives on an acyclic support to which the marked-set lemma applies.

**An infinite-type growth test.** There is also a way to select the exterior when a connected infinite-type $B$ with $F|_B=0$ is given. Suppose $G|_B$ is nonpositive and strictly negative at some vertex. More generally one may require $G$ strictly negative on the limiting ray of the late preprojectives or of the late preinjectives of $B$. Test each direction of crossing separately. Delete $B$ and all outside vertices incident to a crossing in the opposite direction. Mark the remaining outside endpoints of crossings in the chosen direction. Run the one-sign test for an exceptional $V$ with $F(V)<0$ meeting at least one mark. This is a union of at most one test per vertex.

A positive result gives a solution of the original two-sign problem. Indeed, on $B$ take an exceptional $U$ in the indicated sequence of late slices. Every coordinate grows without bound, and $G(U)$ tends to minus infinity. This follows from the sincerity proof for nonpositive coefficients, and for the ray criterion from Perron convergence in wild type or periodic translation by positive multiples of the radical in affine type. The ray sign tests use the same exact algebraic signs as the slice-index calculation. The two disjoint supports have zero Hom both ways. Their sole nonzero extension dimension $q$ counts, over the crossing arrows, the sum of products of endpoint dimensions. It tends to infinity. The first rank-two exceptional class $[V]+q[U]$ has values $F(V)$ and $G(V)+qG(U)$, giving both strict signs for a sufficiently late choice. This is a polynomial sufficient test for the specified $B$. The growth argument proves existence without constructing the large translate. [Slice estimates](#recovering-the-slice-index-in-polynomial-bit-time)

**General crossed sides.** For clarity, here are the remaining choices in the side reduction. Assume independent $S$, $G|_A=F|_D=0$, and connected sides with an inactive mark on each side for its respective row. The common-separator case where deleting all but one mark permits both one-sign tests has already been decided by gluing lines. Otherwise the following is an exact existential criterion.

1. On the $F$ side choose the distinct preprojective types on levels $0,\ldots,2s-1$ that occur, and positive multiplicities. Require a rigid sum containing a negative summand and use $s=4d^2+d$ in that side's rank. Apply the same rule in the dual of the $G$ side. A Dynkin side instead uses its entire finite list and arbitrary nonnegative multiplicities, requiring rigidity and the strict sign directly.
2. On each infinite-type side form $p,Z,J_v$ of the common translation. In ${}^\perp Z$ choose a rigid $N'$ subject to the ambient type and level conditions there, and require the translated total row value to be negative. This specifies the side, including the boundary spaces and the two diagonal and one off-diagonal terms of its endomorphism action. In particular the chosen preprojectives and their multiplicities enter the smaller problem through the embedding of ${}^\perp Z$, the modules $Z,J_v$, and the row test. On the dual side return to the original orientation by duality.
3. Require equal dimensions at each mark and choose identifications of those spaces. Test the difference map to the direct sum of the boundary endomorphism spaces for surjectivity and scalar kernel. For given representations, existence of identifications is equivalent to the corresponding maximal-rank condition at generic identifications, since maximal minors define an open condition and the product of general linear groups is irreducible. One may use $(P,Q)\mapsto(J_v P_v-Q_vJ_v)_v$ with $J_v$ here denoting the chosen identification at that mark.

Necessity follows from restriction of rigidity and the transjective bounds. Sufficiency follows by inverse translation and the gluing sequence. The list bound counts the individual transjective types. The subset, multiplicities and remaining objects of the smaller categories in steps 1–2 are still quantified. The fixed-exterior test dispenses with these choices when the designated exterior has one given summand type and the other row vanishes on the filling blocks. [Transport](#transjective-bounds-and-transport-on-a-side-with-an-inactive-mark) · [Gluing sequence](#marked-sets-and-larger-separators)

### A capacity bound and the fixed exterior decision with cycles

**Capacity lemma.** Let $K$ be exceptional, work on its support, and let $T$ be a proper predecessor-closed subset. Write $k=[K]$ and let $r^{(j)}$ count arrows from the vertices of $T$ to a single outside vertex $j$. For any linear row $g$ on $T$ there is one wide subcategory of $T$, with simple matrix $P$, such that for $E_T$ the Euler matrix on $T$ and $D=P(P^TE_TP)^{-1}P^T$,

$$g(k|_T)\ \ge\ \sum_{j\notin T} k_j\,gD r^{(j)}.$$

In particular if a row $G$ on the whole support satisfies $G(k)<0$, some single outside vertex $j$ admits a $G$-negative exceptional on $T\cup\{j\}$ with dimension one at $j$.

**Proof.** Write $U=K|_T$ and $r=\sum_{j\notin T}k_jr^{(j)}$. The exits specify a map $\phi:U\to I_r$ to the injective with socle multiplicities $r$. The map $h\mapsto\phi h$ on $\operatorname{End}(U)$ is injective. A kernel element extends by zero to an endomorphism of $K$ since all crossing arrows leave $T$. Being scalar and zero at an outside vertex it vanishes.

Order the distinct summand types $W_i$ of the rigid $U$ in exceptional order, with column matrix $P_0$, multiplicity vector $n$ and nonnegative upper unitriangular $H=P_0^TE_TP_0$. Testing injectivity on maps out of each $W_i$ gives $Hn\le P_0^Tr$ by rigidity. Minimize $gP_0z$ subject to $Hz\le P_0^Tr$, $z\ge0$, over the reals. The set is compact because of the nonnegative entries and unit diagonal. At an optimizing vertex delete every zero variable together with its corresponding row. Reoptimize on this principal subsystem. The previous point remains feasible, and each deletion strictly reduces the number of variables. Eventually the list is empty or an optimizing vertex has all entries positive. In the latter case every remaining upper bound is tight, since the vertex requires that many independent tight constraints. With $P'$ the surviving columns the resulting dimension vector is

$$P'(P'^TE_TP')^{-1}P'^Tr.$$

Changing from these exceptional columns to the simple basis of their wide closure gives $Dr$, with value at most $g(k|_T)$. Use zero for the empty list. Taking $g=G|_T$, the bound gives $\sum_j k_j(G_j+gDr^{(j)})<0$. Choose a negative bracket and apply (W) on $T$ with mark $j$. This proves the claim for every such $T$ in the support. [Formula (W)](#optimizing-fillings-of-a-fixed-exterior-module) $\square$

**Theorem.** In the fixed exterior problem above with the inherited row $G(K)=\chi(K,Y)$, the test for a solution restricting to a positive number of copies of the given exceptional $V$ takes polynomial bit time also when the collapsed quiver has directed cycles. The only requirements on the exterior are $F(V)<0$ and $F$ zero on the remaining vertices. The dual theorem holds with the roles of the rows exchanged.

**Setup.** Denote the mark by $u$, put $p=G(V)$, and use $G$ also for the induced row, so $G_u=p$. Every call below on a vertex set containing $u$ is the one-sign test for $G<0$ with $u$ required, on the indicated induced acyclic subquiver. Use the connected component of $u$. A successful call suffices by extension by zero and the fixed exterior equivalence. The representing functor used by the one-sign lemma is computed in the original ambient category and restricted along the full exact extension-closed embedding of this subquiver. Activity increases under enlargements to other acyclic full subquivers, by extension by zero. For $G$, activity is predecessor closed by the boundary lemma.

Accept for $p<0$ using the mark alone. Delete every vertex joined to $u$ in both directions, since the cycle lemma excludes it in the support of any solution meeting $u$. Write $O$ for the remaining out-neighbors and $C$ for all other remaining vertices apart from $u$. Test $C\cup\{u\}$ and each $\{u,b\}$ with $b\in O$. These are acyclic. If all fail, every $G_b$ on $O$ is nonnegative by predecessor closure on the two-vertex subquiver. Explicitly, when $p=0$ the first Kronecker root $(1,m_{ub})$ has value $m_{ub}G_b$. For $p>0$ the coevaluation argument below forces any negative $b$ with $u\to b$ to have an arrow back to $u$, so it has already been deleted. If $O$ is empty reject. Otherwise compute the active set $T$ of $C$. If $T$ is empty reject, since every remaining coefficient is then nonnegative.

**Structure after the sink test.** For $p=0$ there is no arrow from $T$ to $u$. Indeed an exceptional negative witness in $C$ meeting the tail of such an arrow forms an orthogonal pair with the mark. The crossing dimension is positive, so a first Kronecker root gives a negative witness meeting $u$.

Suppose $p>0$. The mark represents $V$ in the original ambient category. Since $V\in Y^\perp$, $(V,Y)$ is an exceptional pair. Thus $\dim\operatorname{Hom}(V,Y)=p$ and the coevaluation $V\to Y^p$ is mono or epi. A monomorphism would make $\operatorname{Ext}^1(V,W)$ a quotient of $\operatorname{Ext}^1(Y^p,W)=0$ for every $W$ in the image of the collapse, by heredity. An outgoing arrow from $u$ supplies a nonzero such extension. Hence the coevaluation is epic, giving a surjection

$$\operatorname{Ext}^1(W,V)\twoheadrightarrow\operatorname{Ext}^1(W,Y^p).$$

In particular each negative vertex $i$ has at least $p(-G_i)$ arrows to $u$, by taking $W$ to be the simple there. These first extensions agree with the ones in the ambient category by extension closure.

On the full subquiver of $u$ and the negative vertices of $C$, the injective at $u$ has $G$-value at most $p-p\sum_{G_i<0}G_i^2$ by path counting. Since the sink test failed and $T$ is nonempty, there is exactly one negative vertex $r$, with $G_r=-1$ and precisely $p$ arrows to $u$. For any negative exceptional $W$ in $C$, the crossing dimension $q$ to $u$ satisfies $q\ge p\dim W_r$. The first Kronecker root $q[W]+[S_u]$ has nonnegative value by failure of the sink test. Thus $q(-G(W))\le p$. It follows that $\dim W_r=1$, $G(W)=-1$, and $W$ vanishes at every positive vertex. Hence $T$ is precisely the component of $r$ after deleting the positive vertices of $C$. Indeed every connected acyclic quiver admits a sincere exceptional by the Dynkin highest root or the sincerity lemma. This component is Dynkin with highest-root coordinate one at $r$. Otherwise it has an exceptional with coordinate greater than one there, by the highest root or the unbounded coordinate growth of the preprojective slices. Such a module would have negative value, a contradiction. In particular the undirected graph of $T$ is a tree. [Slice growth](#simultaneous-strict-inequalities-on-transjective-modules)

**Remaining calls.** Perform the following tests for each $b\in O$, discarding a proposed test set whenever its induced quiver has a directed cycle.

1. Test $u,b$ together with $T$ minus all heads in $T$ of arrows from $b$.
2. For $p=0$ also test $T\cup\{u,b\}$. For $p>0$ and each arrow $b\to i$ with $i\in T$, test $u,b$ together with the vertices of the unique path from $i$ to $r$ in $T$, allowing the singleton path.

Accept if any call succeeds, and otherwise reject.

**Completeness.** Let $J$ be the support of a solution. It induces an acyclic quiver. Put $T'$ equal to the active set of $J\cap C$ for the row $G$. This set is contained in $T$ and contains all negative vertices of $J$, since $p$ and the coefficients on $O$ are nonnegative.

Suppose some $b\in J\cap O$ sends an arrow to a vertex $i\in T'$. For $p=0$, $T\cup\{u,b\}$ is acyclic since $T$ sends no arrow to $u$. The active vertex $i$ makes $b$ and then $u$ active. For $p>0$ a negative indecomposable witnessing $i$ in $J\cap C$ has connected support in $T$ containing $r$. Thus the entire tree path from $i$ to $r$ lies in $J$. A sincere exceptional on this path has negative value, so $i$ is active there. The corresponding call in step 2 lies in $J$ and succeeds by predecessor closure.

In the remaining case $T'$ is predecessor closed in $J$. This holds inside $J\cap C$ by the boundary lemma, the mark has no arrow into $C$, and there are no arrows from $J\cap O$ into $T'$ by the case assumption. Apply the capacity lemma to $T'$ in $J$. It gives a negative exceptional on $T'$ plus one exterior vertex $b$, meeting $b$. A choice in $C$ would contradict the definition of $T'$. The mark itself would contradict the failed sink test. Therefore $b\in J\cap O$. All of $T'$ survives the deletions in step 1 for $b$. The resulting call is acyclic since $u$ has only the outgoing neighbor $b$ there and $b$ has no outgoing arrow to the retained part of $T$. The witness gives activity of $b$, hence of $u$. This proves completeness.

There are $O(n^2)$ calls including activity queries, with only induced-subquiver restrictions and the original attachment counts. The bit complexity is polynomial by the one-sign lemma. The test also admits a witness of mark dimension one whenever it accepts, by the marked-set lemma on the successful induced subquiver. $\square$

### Multiplicity hypothesis

We write $m_{ij}$ for the number of arrows $i\to j$. The next test uses the following **multiplicity hypothesis** on the chosen presentation, where $[z]_+=\max(z,0)$.

$$m_{ij}\ \ge\ [F_i]_+[-F_j]_+ + [-G_i]_+[G_j]_+\qquad(i\ne j).\tag{C}$$

For compatible nonadjacent simples $X=S_x,Y=S_y$ this holds in the contraction presentation. Indeed the combined map into $x$ and the combined map out of $y$ are isomorphisms by perpendicularity. Consequently $F_i$ is the number of $i\to x$ arrows minus the number of $x\to i$ arrows, and $G_i$ is the number of $y\to i$ arrows minus the number of $i\to y$ arrows. The contracted quiver keeps a distinct arrow for every two-path through either deleted vertex. In particular if $F_r=p>0$ and $F_u=-s<0$, there are $p$ choices of $r\to x$ and $s$ choices of $x\to u$. The resulting $ps$ arrows $r\to u$ give the first lower bound in (C). The paths through $y$ supply the second. For general presentations (C) is an explicit input test. [Contraction proof](#a-rank-test-for-simple-endpoints)

**Scope of (C).** The several-crossing test below uses the displayed numerical hypothesis, so any presentation satisfying it suffices. Simplicity of the two endpoints in an ambient acyclic section guarantees (C) for the contraction. There are compatible regular pairs for which every ambient section obtained by source and sink reflections violates (C).

For example, take the directed unit path $0\to1\to2\to3\to4\to5$ with three additional arrows $0\to5$. Take $X$ to be the unit interval on $1\to2$ and $Y=S_4$. These are exceptional and orthogonal in both directions, by disjoint supports with no edge between them. Thus they extend to a cluster. All interior simples and $X$ are regular by the two invariant cones for this path. Source and sink reflections carry regulars to regular modules. They preserve the short exact sequence $0\to S_2\to X\to S_1\to0$, since they preserve its derived triangle and all three terms are modules in the new section. Hence $X$ stays nonsimple. [Path cones](#a-case-where-the-unique-solution-in-the-perpendicular-category-is-regular) · [Section conventions](P11-TRANSJECTIVE.md#sections-and-the-two-reference-orders)

In fact $S_1,S_3$ belong to $\mathcal H$, as is seen directly from the maps and Euler pairings. In particular $\operatorname{Hom}(S_1,X)=0$ because $X$ has an isomorphism on $1\to2$, and $\chi(S_1,X)=0$. In the ambient lattice every class $w$ satisfies

$$\chi(S_1,w)-\chi(w,S_1)=w_0-w_2=-\chi(w,X).$$

This identity transports to every section and its right side vanishes on the new $\mathcal H$. Thus the transported $S_1$ has equal left and right Euler pairings with every class of the new perpendicular category. In an acyclic quiver such an indecomposable is an isolated simple. Indeed a source in its connected support with an outgoing edge in that support would have unequal pairings with the module. Its support is therefore a singleton, and pairing with the remaining simples excludes all incident arrows. Now $F(S_1)=1$ and $F(S_3)=-1$ persist under transport, so some other perpendicular simple has negative $F$. Condition (C) would require an arrow from the isolated vertex to that simple. This proves the claimed restriction even under arbitrary sequences of hereditary section changes.

### Removing a wing of a nonsimple regular endpoint

Suppose $X=[l]W$ has quasi-length $l\ge2$ and quasi-top $W$ in a wild hereditary category $\mathcal C$. Assume $X,Y$ are exceptional and orthogonal in both directions. Write $Q_i=\tau^i W$ for $0\le i<l$ and $\mathcal L$ for the hereditary subcategory generated by $Q_0,\ldots,Q_{l-2}$. Put $\mathcal D={}^\perp\mathcal L$ in $\mathcal C$.

**Proposition.** The category ${}^\perp X$ is a product of $\mathcal L$ of type $A_{l-1}$ and $\mathcal B={}^\perp (Q_0,\ldots,Q_{l-1})$. If $Y$ belongs to $\mathcal L$, the two strict signs are impossible. Otherwise the two-sign problem is equivalent, with the same feasible exceptional objects, to the problem in $\mathcal D$ with endpoints $Q_{l-1},Y$. The ambient rank drops by $l-1$. There is a dual reduction at $Y$.

**Proof.** The wing epimorphisms down to $W$ have exceptional targets by [the quasi-top argument](#reaching-the-quasi-top). The successive kernels are the translates of $W$, giving a filtration of $X$ with classes $Q_0,\ldots,Q_{l-1}$ from top to bottom. Put $a_j=\chi(W,\tau^j W)$. We have $a_0=1$, $a_1=-1$. For $j\ge2$ the extension space from $W$ to $\tau^j W$ vanishes since its dual is $\operatorname{Hom}(W,\tau^{1-j}W)=0$ by the quasi-simple brick lemma. Thus $a_j\ge0$ for $j\ge2$. The Coxeter identity gives

$$1=\chi(X,X)=l+\sum_{j=1}^{l-1}(l-j)(a_j-a_{j+1})=1-\sum_{j=2}^l a_j.$$

Consequently $a_2=\cdots=a_l=0$. Rigidity of $W$ gives $\operatorname{Hom}(W,\tau W)=0$. The same brick lemma kills the reverse Hom spaces, so all distinct $Q_i$ are Hom-orthogonal. Translation and duality now give just one extension from $Q_i$ to $Q_{i+1}$ for $0\le i<l-1$ and zero for every other ordered pair. [Kerner, §§1–2, especially Lemma 2.1](https://www.impan.pl/shop/en/publication/transaction/download/product/87692)

Their full extension closure is the hereditary path category $0\to1\to\cdots\to l-1$ with those simples. In this category $X$ is the full interval, both the projective at $0$ and the injective at $l-1$. Thus $\mathcal L\subset{}^\perp X$ and $F$ on $\mathcal L$ is the nonnegative coordinate at $0$. Inside ${}^\perp X$ the left perpendicular to $\mathcal L$ equals $\mathcal B$, by the filtration of $X$ and the long exact Hom sequence. For $V\in\mathcal B$ and $i<l-1$,

$$\operatorname{Ext}^1(Q_i,V)^*\cong\operatorname{Hom}(V,Q_{i+1})=0,\qquad
\operatorname{Hom}(Q_i,V)^*\cong\operatorname{Ext}^1(V,Q_{i+1})=0.$$

Hence the two subcategories are orthogonal in both directions. They generate ${}^\perp X$ because adjoining a complete exceptional sequence of the perpendicular to one of $\mathcal L$ gives a complete exceptional sequence there. The category of direct sums from these two factors is already closed under kernels, cokernels and extensions by orthogonality. This proves the product assertion. [Hubery–Krause, hereditary subcategories and completeness](../papers/hubery-krause-1310.1907/main.tex#L1397)

A feasible indecomposable must belong to $\mathcal B$ since $F\ge0$ on $\mathcal L$. It then has $G=0$ if $Y\in\mathcal L$. Otherwise $Y\in\mathcal B$ by indecomposability. The module $Q_{l-1}$ belongs to $\mathcal D$ by the path calculation. It is orthogonal to $Y$ in both directions by orthogonality of $X,Y$, the filtration and the two vanishings above. In $\mathcal D$ its left perpendicular is exactly $\mathcal B$. On that category $\chi(X,-)=\chi(Q_{l-1},-)$ by the same vanishings. The condition of belonging to $Y^\perp$ and the second row are unchanged by full exact extension-closed inclusion. This proves the reduction. The rank follows from the length of the removed exceptional sequence. Duality interchanges the endpoints and the two rows. $\square$

### A connected obstruction to (C) with quasi-simple endpoints

**Proposition.** There are compatible Hom-orthogonal quasi-simple regulars $X,Y$ for which $\mathcal H$ is connected and every hereditary presentation obtained by changing the ambient section violates (C).

**Proof.** Use the unit path $0\to1\to2\to3$ with two more arrows $0\to3$. Write $E$ for its Euler matrix. The all-ones vector has negative Euler norm, so the quiver is wild. Take $Y=S_1$ and take $X$ of dimension $(3,3,3,1)^T$ with identities on the first two arrows and the three coordinate functionals on the arrows ending at $3$. The identities identify the three endomorphisms at vertices $0,1,2$. The functionals force this common endomorphism to be scalar. Since $\chi(X,X)=1$, $X$ is exceptional. Both Hom spaces between $X$ and $Y$ vanish by the identities incident to $1$, and both Euler pairings vanish. This proves compatibility, and the rigid sum extends to a cluster.

Here $\Phi=-E^{-1}E^T$ has characteristic polynomial $z^4-5z^3-3z^2-5z+1$. For $D=\Phi$ or $\Phi^{-1}$, the first columns $v_j=D^j v_0$ are as follows.

| $v_0$ | $D$ | $v_1$ | $v_2$ | $v_3$ |
|---|---|---|---|---|
| $[X]$ | $\Phi$ | $(21,8,8,8)$ | $(118,55,42,42)$ | $(666,312,249,236)$ |
| $[X]$ | $\Phi^{-1}$ | $(2,2,0,3)$ | $(6,4,7,16)$ | $(30,33,42,86)$ |
| $[Y]$ | $\Phi$ | $(0,0,1,0)$ | $(2,0,0,1)$ | $(9,5,3,3)$ |
| $[Y]$ | $\Phi^{-1}$ | $(1,0,0,2)$ | $(3,3,5,9)$ | $(18,20,24,51)$ |

The last column dominates the preceding three in each row. The recurrence $v_{j+4}=5v_{j+3}+3v_{j+2}+5v_{j+1}-v_j$ preserves this property and nonnegativity. This proves regularity in both cases. The simple $Y$ is quasi-simple. A regular exceptional in rank four has quasi-length at most two. Quasi-length two for $X$ would require $[X]=(I+\Phi)[W]$ with $W$ the quasi-top, whereas $(I+\Phi)^{-1}[X]=(1/3,2,1/3,0)^T$. Thus $X$ is quasi-simple too. [Quasi-length bound](../papers/buan-reiten-affine-math0507113/br.tex#L121)

The class lattice of $\mathcal H$ is the integral solution space of $\chi(w,X)=\chi(Y,w)=0$. Indeed adjoining $X$ on the left and $Y$ on the right to an exceptional basis of $\mathcal H$ gives an integral basis by the unitriangular Euler matrix, and the equations set the two extra coefficients to zero. This description transports under every ambient section change since $X,Y$ stay regular modules and the equivalences preserve the Euler form. In our coordinates the equations read $-2w_0+2w_2+w_3=0$ and $w_1-w_2=0$. Take the lattice basis $P$ with columns $(1,0,0,2)^T$ and $(0,1,1,-2)^T$. Direct multiplication gives

$$V=P^TEP=\begin{pmatrix}1&-1\\-6&7\end{pmatrix},\qquad f=[X]^TEP=(-13,16),\qquad fV^{-1}f^T=-17.$$

Under a unimodular basis change $T$, the data become $(T^TVT,fT)$. Both $fV^{-1}f^T$ and the absolute off-diagonal entry of $V-V^T$ are invariant. The latter is five. Thus every topologically ordered simple basis gives the connected five-arrow quiver with Euler matrix $\left(\begin{smallmatrix}1&-5\\0&1\end{smallmatrix}\right)$. The negative invariant forces opposite signs on the two entries of the new row. Condition (C) would require the row to be $(p,-q)$ with $p,q>0$ and $pq\le5$, since all arrows point forward. But then

$$-17=p^2+q^2-5pq\ge-3pq\ge-15,$$

a contradiction. $\square$

**Feasibility in this example.** Use the class $(1,0,0,2)^T$ with the two coordinate inclusions on the parallel arrows. This module $K$ has only scalar endomorphisms and Euler norm one. In a map $K\to X$, the identity in $X$ at $0\to1$ kills the component at $0$, and the two inclusions then kill the component at $3$. Also $\operatorname{Hom}(Y,K)=0$ by disjoint supports. The two perpendicular equations therefore put $K$ in $\mathcal H$, with $F(K)=-13$ and $G(K)=-1$.

**Infeasibility with the same obstruction to (C).** Consider instead the acyclic arrows $0\xrightarrow{2}1$, $0\to3$, $1\xrightarrow{3}2$ and $1\to3$. Put $X=(0,1,0,1)^T$ with identity at $1\to3$, and $Y=(0,3,1,0)^T$ with the three coordinate projections at $1\to2$. Both endomorphism algebras are scalar, both Euler norms equal one and both mutual Euler pairings vanish. A map $X\to Y$ vanishes by the three projections, and a map $Y\to X$ vanishes by the identity. The two modules extend to a cluster.

The triple edge gives wild type. The Coxeter polynomial is $z^4-13z^3-19z^2-13z+1$. In the notation of the previous table, direct multiplication gives

| $v_0$ | $D$ | $v_1$ | $v_2$ | $v_3$ |
|---|---|---|---|---|
| $[X]$ | $\Phi$ | $(16,8,3,0)$ | $(230,111,21,24)$ | $(3291,1602,312,317)$ |
| $[X]$ | $\Phi^{-1}$ | $(3,6,18,8)$ | $(17,90,252,99)$ | $(262,1289,3615,1452)$ |
| $[Y]$ | $\Phi$ | $(51,24,8,3)$ | $(705,342,64,72)$ | $(10128,4929,962,975)$ |
| $[Y]$ | $\Phi^{-1}$ | $(6,12,35,18)$ | $(36,183,514,201)$ | $(531,2622,7352,2952)$ |

Again the recurrence preserves nonnegativity and dominance of the last column, proving regularity. The vectors $(I+\Phi)^{-1}[X]=(1,0,-1/3,3)^T$ and $(I+\Phi)^{-1}[Y]=(-1/3,1/3,-2,16/3)^T$ exclude quasi-length two, so both endpoints are quasi-simple.

The perpendicular equations $w_3=3w_0$ and $3w_1=8w_2+3w_3$ give the lattice parametrization

$$w=(p,3p+8q,3q,3p)^T,\qquad p,q\in\mathbb Z.$$

Every module has $p,q\ge0$, while the two strict inequalities $3p-q<0$ and $-6p+3q<0$ require $q>3p$ and $q<2p$. Thus there is no solution. In these coordinates the Euler matrix and the rows are

$$V=\begin{pmatrix}1&-19\\0&1\end{pmatrix},\qquad f=(3,-1),\qquad g=(-6,3).$$

The skew invariant gives $19$ arrows. The two row invariants are $fV^{-1}f^T=-47$ and $gV^{-1}g^T=-297$. In any topologically ordered simple basis both rows must have entries of opposite signs. Under (C) the first would have signs $(+,-)$ and the second $(-,+)$. For absolute entries $a,b$ the invariant is $a^2+b^2-19ab\ge-17ab$. The two products would therefore sum to at least $\lceil47/17\rceil+\lceil297/17\rceil=21$, exceeding $19$. In particular the two rows overlap in every such basis, and (C) fails in every ambient section.

### Structure and decision on a directed cut

**Structure on one side.** Consider a full subquiver on which $F$ has some negative coordinate. Suppose the first lower bound in (C) holds there and a positive vertex $r$ is inactive for $F$. Then there is a unique vertex $u$ with $F_u<0$, and $F_u=-1$. Every negative exceptional $W$ has $\dim W_u=1$. All positive vertices $h$ are inactive and each has exactly $F_h$ arrows to $u$ with no other edges to active vertices. The active set is the connected component of $u$ after removing the positive vertices. This is a Dynkin diagram with $u$ of mark one.

**Proof.** Write $p=F_r$. On the full subquiver consisting of $r$ and all negative vertices, take the indecomposable projective at $r$. Its dimension at $r$ is one and its dimension at each negative $j$ counts paths from $r$ to $j$, hence is at least $m_{rj}$. Inactivity and (C) give

$$p\ \ge\ \sum_{F_j<0}m_{rj}(-F_j)\ \ge\ p\sum_{F_j<0}F_j^2.$$

Thus there is precisely one negative $u$, with $F_u=-1$ and $m_{ru}=p$.

Take any negative exceptional $W$. Its support is active, so $r$ is outside it and all incident edges to it point from $r$ by the boundary lemma. The disjoint supports give a Hom-orthogonal exceptional pair $(S_r,W)$ with

$$q=\dim\operatorname{Ext}^1(S_r,W)=\sum_jm_{rj}\dim W_j\ge p\dim W_u>0.$$

The rank-two category gives an exceptional class $[S_r]+q[W]$. Inactivity at $r$ yields

$$p\ge q(-F(W))\ge p\dim W_u\,(-F(W)).$$

Both integer factors on the right are positive, so both equal one and $q=p$. As $F_u=-1$, this leaves zero dimension at every positive vertex. Repeating the argument at each positive $h$ gives $m_{hu}=F_h$ and excludes any further incidence to the support of any negative witness.

Every negative witness lies in the component of $u$ specified in the assertion. Every vertex there occurs in a negative witness, for instance a sincere exceptional module of that component. In Dynkin type take the highest root, and in infinite type use the sincerity lemma. Infinite type would in fact give an exceptional with $u$-coordinate greater than one. In the proof by affine subdiagrams the affine coefficients become arbitrarily large in every entry by the positive period increments. The arrow-addition identity preserves these lower bounds and the block inverse propagates them to each added vertex, using $J\ge vHu-z$ and $J(0)=1$. Hence the component is Dynkin and the highest root has coordinate one at $u$. $\square$

**Several-crossing test.** Suppose the vertices are partitioned as $A,D$, with every crossing arrow pointing from $A$ to $D$. Assume $G|_A=F|_D=0$, $F_i\ne0$ on $A$ and $G_j\ne0$ on $D$. Assume (C) inside both sides. There is an exceptional module with both strict negative values if and only if some crossing arrow joins an $F$-active vertex of $A$ to a $G$-active vertex of $D$. This gives a polynomial bit test and, on success, a solution of total dimension at most $D_0(1+TD_0^2)$ in the notation of the bridge criterion.

**Proof.** On an active crossing take the two exceptional witnesses from the one-sign lists. They have disjoint supports and all crossing arrows go in the same direction. With $q$ the sum of the products of the two dimensions over the crossing arrows, $1\le q\le TD_0^2$. As in the bridge proof the class $[U]+q[V]$ works.

Conversely let $K$ be a solution with dimension vector $k$. Restricting a rigid module to either side preserves rigidity by projecting the change-of-basis differential. On each side some indecomposable summand of the restriction has negative value by additivity. Each such summand must meet a crossing arrow with positive dimension at its other end, since otherwise it would split off from $K$. If either side is entirely active, the negative summand on the other side thus gives the required crossing.

Suppose there is no active crossing. Both sides have inactive vertices, which must have positive coefficients since negative vertices are active by their simples and all coefficients on the respective sides are nonzero. By the structure theorem and its dual, the active sets are singletons $u\in A$ and $v\in D$. The only arrows incident to $u$ inside $A$ are $F_i$ arrows $i\to u$ for each $i\in A\setminus\{u\}$. Dually the only arrows incident to $v$ inside $D$ are $G_j$ arrows $v\to j$ for $j\in D\setminus\{v\}$. Put

$$p=\sum_{i\in A\setminus\{u\}} F_i k_i,\qquad q=\sum_{j\in D\setminus\{v\}}G_j k_j.$$

The strict signs say $k_u>p$ and $k_v>q$. The incoming dimension sum at $u$ equals $p$. The combined outgoing map at $u$ must be injective. Otherwise a nonzero functional annihilating the incoming images, followed by a nonzero vector in the outgoing kernel, gives a nonzero endomorphism supported just at $u$. This contradicts the scalar endomorphism property since $k_v>0$. Dually the combined incoming map at $v$ must be surjective. Their arrows are disjoint because $u\to v$ is absent. They therefore contribute at least $k_u^2+k_v^2$ to $\sum_{i\to j}k_i k_j$, with arrows counted individually. The internal arrows already listed contribute $p k_u+q k_v$, which is at least $p^2+q^2\ge\sum_{i\ne u,v}k_i^2$ by the positive integral weights. This gives Euler norm at most zero, contradicting exceptionality. $\square$

### Absorbing neutral regions and reflecting two endpoints

Call a connected component of the full subquiver on $\{i:F_i=G_i=0\}$ a neutral region. Suppose an exceptional solution restricts on a given exterior to copies of an exceptional $V$ with $F(V)<0$, and $F$ vanishes off the exterior. Let $R$ be a union of neutral regions off the exterior whose only neighbors outside $R$ are on the exterior. Then some solution restricts on the enlarged exterior to a single exceptional object.

Indeed collapse $V$ to a mark and restrict to the acyclic support of the given solution. Apply the marked-set lemma to $G$ there, obtaining a solution with mark dimension one. Restrict it to $R$ and the mark, taking zero on any deleted vertices. This restriction is rigid. Any summand missing the mark would split off globally because there are no other attachments. Hence the restriction is indecomposable and exceptional. The full exact extension-closed embedding undoing the collapse preserves exceptionality on the enlarged exterior and the signs globally. This proves simultaneous absorption for all such regions. The argument preserves existence starting with a prescribed isotypic restriction. [Collapse](#collapsing-a-prescribed-boundary-category) · [Marked sets](#marked-sets-and-larger-separators)

**Two reflections.** Suppose the row supports are disjoint, each row has a negative entry and (C) holds within each support. Suppose also that each support, considered alone, contains an inactive vertex for its own row. By the preceding structure theorem on the support of $F$, the sole negative vertex $u$ has coefficient $-1$, and the other coefficients there equal the respective arrow counts $m_{iu}$. Indeed an inactive vertex $r$ has $F_r>0$ and the projective estimate gives $1\ge\sum_{F_i<0} F_i^2$. The first rank-two root on each other vertex and $u$ then forces equality of each arrow count with the corresponding coefficient, as proved above. Dually $G$ has sole negative vertex $v$ of coefficient $-1$ and $G_j=m_{vj}$ on its positive support.

If $u,v$ are adjacent with multiplicity $m$, the first Kronecker root on these two vertices with coordinates $(1,m)$ gives $F=-1$, $G=-m$ in either orientation. In the remaining reflection test assume $u$ is a sink and $v$ a source. The following sufficient test permits neutral regions. Remove $u,v$ and check whether some connected component meets both sets

$$C_u=\{i\notin\operatorname{supp} F:m_{iu}>0\},\qquad C_v=\{j\notin\operatorname{supp} G:m_{vj}>0\}.$$

Indeed the two reflections commute. A solution meets both $u,v$ and neither reflection encounters its annihilated simple. In the reflected dimension vector the two values are

$$k'_u-\sum_{i\in C_u}m_{iu}k'_i,\qquad k'_v-\sum_{j\in C_v}m_{vj}k'_j.$$

Sufficiency follows by taking a sincere exceptional on the indicated component, extending by zero and reflecting back. Both reflected coordinates begin at zero and both weighted sums are positive. The reflections preserve exceptionality. In particular a neutral region meeting both sets suffices. The component test is exact for solutions with $k'_u=k'_v=0$, since their connected support must meet both sets.

### Euler exclusion for mixed orientations

Suppose $F(k)=p-x$ and $G(k)=q-y$, where $x=k_u$, $y=k_v$, $p=\sum_{i\in A}F_i k_i$ and $q=\sum_{j\in D}G_j k_j$. Here $A,D$ are disjoint positive sets with positive integral coefficients, disjoint from the two distinct nonadjacent vertices $u,v$. Assume that the in-neighbors of $u$ are exactly $A$ and the out-neighbors of $v$ exactly $D$, with $1\le m_{iu}\le F_i$ on $A$ and $1\le m_{vj}\le G_j$ on $D$. Assume also that neither $u$ nor $v$ is adjacent to a neutral vertex. Then the two strict signs exclude an exceptional solution. The normalization above gives equality in both multiplicity bounds.

Indeed $x>p$ forces the combined outgoing map at $u$ to be injective. Otherwise a nonzero functional killing all incoming images times a nonzero vector in the outgoing kernel gives a nonscalar endomorphism supported at $u$, since $y>0$. Dually $y>q$ forces surjectivity of the combined incoming map at $v$. Thus these two disjoint arrow sets subtract at least $x^2+y^2$ in the Euler norm. The arrows into $u$ and out of $v$ subtract at least $\sum_{i\in A} k_i^2+\sum_{j\in D} k_j^2$ because $k_i\le p<x$ and $k_j\le q<y$.

All crossings of the neutral part are still available. Endomorphisms of the restriction to that part inject into the sum of its crossing matrix spaces by the differential with exterior endomorphisms zero. A kernel element would extend to an endomorphism vanishing at $u,v$, hence would vanish by exceptionality. The internal Euler norm is at most this endomorphism dimension. Charging the crossing products therefore leaves total Euler norm at most zero, a contradiction. The argument also applies on any proposed support satisfying the hypotheses.

For example take $i\to u\to j\leftarrow v\leftarrow i$ with unit arrows and rows $k_i-k_u,k_j-k_v$. A neutral neighbor can change the answer. Adding the unit path $u\to n\to v$ gives an exceptional solution with dimension one on this path and zero elsewhere. Its arrows along the path are identities, and the Euler norm is one. [Numerical check](checks/p11_euler_exclusion_check.py)

### Bypassing a vertex with both kinds of incidence

Use the normalized disjoint rows of the two-reflection setting, with $u,v$ nonadjacent. Work in the connected component containing both, rejecting if they belong to different components. Write $A$ for the positive support of $F$ and $D$ for the positive support of $G$. The prescribed arrows are $i\xrightarrow{F_i}u$ for $i\in A$ and $v\xrightarrow{G_j}j$ for $j\in D$. Other neighbors may be neutral.

**Bypass test.** Suppose $u$ has an outgoing arrow and the set $I$ of in-neighbors of $u$ outside $A$ is nonempty. Delete $u$, adding a separate shortcut for every directed two-path through it. Feasibility is equivalent to the existence on this new quiver of an exceptional $G$-negative module meeting $I$. The dual test applies when $v$ has an incoming arrow and has an out-neighbor outside $D$.

**Proof.** The bypass is acyclic by the original topological order. It is connected because every former in-neighbor is now adjacent to every former out-neighbor. Representations on it identify with the full subcategory on which the combined incoming map at $u$ is an isomorphism. Indeed give $u$ the sum of all incoming spaces, indexed by the arrows, with summand inclusions. Each outgoing map is specified freely on the summands by the shortcut maps. This gives the inverse to composition along the two-paths, including on morphisms. Vertexwise exactness and the exact sequence of combined incoming maps give an exact, extension-closed embedding. Thus both Hom and first extension spaces are preserved. The row $G$ is inherited since $G_u=0$, and

$$F(k)=-\sum_{i\in I}m_{iu}k_i$$

on this subcategory. This proves sufficiency and permits the polynomial one-sign test on the bypass.

For necessity assume every member of $I$ is inactive for $G$ on the bypass. Fix $i\in I$. Every former out-neighbor $z$ of $u$ is inactive since $i\to z$ and activity for $G$ is predecessor closed. Suppose some former in-neighbor $h$ is active. Then $h\to z$ implies $G_z>0$ by the boundary lemma. Apply the dual of “Structure on one side” on the bypass. The lower bound for $G$ there still holds because all prescribed arrows from $v$ survive. It follows that the only active neighbor of $z$ is $v$, contradicting $h\ne v$. Thus every neighbor of $u$ is inactive on the bypass.

Let $T$ be the active region of the bypass for $G$. It contains $v$ and is predecessor closed in the original quiver, as the bypass changes only arrows away from $T$. A solution with support $J$ has $v\in T\cap J$ and $u\in J\setminus T$. Apply the capacity lemma to $T\cap J$ in $J$. It supplies a $G$-negative exceptional supported in $(T\cap J)\cup\{j\}$ meeting an exterior $j$. Since $G_j\ge0$, the connected support must meet $T$ as well. Consequently $j\ne u$, and the induced quiver on these vertices agrees with the bypass. The same exceptional would make $j$ active there, a contradiction. $\square$

There are at most $n$ one-sign calls. The new multiplicities are bounded by $\beta+\beta^2$ for maximum input multiplicity $\beta$. The dual proof reverses the quiver and exchanges $F,G$ and $u,v$.

A direct construction is available when both extra sets $I$ and $J'=\{j\notin D:m_{vj}>0\}$ are nonempty. Apply both bypasses, using the combined outgoing isomorphism at $v$. They commute by nonadjacency. The two rows become the negatives of the extra sums. Any connected component after both deletions meeting $I$ and $J'$ gives a solution by lifting a sincere exceptional. In the absence of neutral neighbors of $u,v$, this succeeds whenever $u$ has an outgoing arrow or $v$ has an incoming arrow. Indeed in the former case $J'\subseteq A$, so each of its vertices and each vertex in $I$ acquires a shortcut to a common out-neighbor of $u$. The other case follows by duality.

**Example.** Take the unit paths $v\to a\to u$, $v\to b\to u$, and the arrows $v\to c,u\to c$, with $F=a-u$ and $G=b+c-v$ in dimensions. Use dimensions $(u,v,a,b,c)=(2,3,1,1,1)$, coordinate forms at $v$, the two coordinate inclusions into $u$, and $(1,1)$ on $u\to c$. Endomorphisms are diagonal at $v,u$, and the last arrow makes all the scalars equal. The Euler norm is $16-15=1$, and both values are $-1$. Deleting $c$ leaves a unit cycle with two strict positive jumps in the traversal $b,v,a,u,b$, forcing Euler norm at least two by the half-sum of squared jumps. Changing just the incoming dimension at $u$ by the reflection formula would replace 2 by zero and increase the norm by two from the lost outgoing product. The bypass retains the two unrestricted maps to $c$.

For the ambient realization use $v\to a\to x\to u$, $v\to y\to b\to u$, $y\to c,u\to c$. Before adding $c$, the two paths form an affine cycle and the simples at $x,y$ have defect zero. The translate argument for the branch family gives regularity after adding $c$. Contracting at $x,y$ gives the specified quiver and rows. [Regularity under enlargement](#branches-at-an-independent-separator)

### Composing through an endpoint with prescribed inputs

Suppose $u$ is a vertex of an acyclic quiver with $G_u=0$. Put $p=\sum_i m_{iu}k_i$, $o=\sum_j m_{uj}k_j$ and $x=k_u$. For the row $F(k)=p-x$, replace the quiver by the bypass at $u$ and the row by $F'=p-o$, retaining $G$ off $u$. This preserves existence of an exceptional solution of the two strict inequalities. In the opposite quiver the dual rule handles prescribed outputs. This reduction is valid for arbitrary $G$ with $G_u=0$.

**Proof.** A solution on the bypass lifts by making the combined outgoing map an isomorphism. This is the dual of the preceding embedding. In particular $x=o$ after lifting. Conversely let $K$ be a solution with combined maps

$$P\xrightarrow{L} K_u\xrightarrow{R} O,\qquad \dim P=p,\quad \dim O=o.$$

Here $P,O$ are the incoming and outgoing direct sums, one copy per arrow. Rigidity implies full rank of $L$, which is injective by $x>p$. The combined map $R$ is injective as well. A nonzero vector in its kernel times a nonzero functional killing the image of $L$ would be an endomorphism supported at $u$. This contradicts scalar endomorphisms since $G(k)<0$ requires support away from $u$.

Composing gives a rigid module on the bypass. Indeed for any variation $D$ of the shortcuts, interpreted as a single block matrix, vary $R$ by $DL^-$ for a left inverse $L^-$ and fix $L$. The variation of $RL$ is $D$. All retained arrows can vary independently too. By rigidity these variations come from changes of basis, whose component at $u$ cancels in the composite. Thus the differential on the bypass is surjective.

Decompose the resulting rigid module into indecomposables. Injectivity of $RL$ gives $p_i\le o_i$ on each summand for its incoming and outgoing dimension totals. Equality on a summand would put its entire outgoing space inside $\operatorname{im}(RL)$. The idempotent projecting to that summand acts on $O$ by a map $e_O$ with image in $\operatorname{im}(R)$. Thus it preserves $\operatorname{im}(R)$, and $R^{-1}e_O R$, using the inverse on the image, defines an idempotent at $u$. Commutation with $RL$ and injectivity of $R$ give commutation with $L$, so the projection lifts to $K$. Since $o\ge x>p$, the equality summand would be proper, contradicting indecomposability. Every summand therefore has $F'<0$. At least one has $G<0$ by additivity, proving the claim. $\square$

If the original rows satisfy (C), the new rows do also. The new positive and negative supports of $F'$ are the in- and out-neighbors of $u$. The new shortcuts give exactly the products $m_{iu}m_{uj}$ required of this row, while the original arrows give the lower bound from $G$. In the inherited setting the outgoing-isomorphism embedding also retains the ambient Euler rows. Each prescribed-input reduction makes a single recursive call, deleting one vertex. In contrast the extra-input test above is terminal and uses at most $n$ one-sign calls.

For a sequence of bypasses in an acyclic quiver, the current arrows $i\to j$ are in bijection with original directed paths from $i$ to $j$ whose internal vertices have all been deleted. Initially this holds for the individual arrows. At deletion of $k$, split each newly eligible path at $k$. The two pieces correspond to a unique pair of current arrows. Conversely each pair concatenates without a repeated vertex by acyclicity. Parallel arrows count separately throughout. Thus at every stage the entire arrow count is bounded by $n(1+T)^n$ for $T$ original arrows counted with multiplicity. Its bit length is $O(\log(2+n)+n\log(1+T))$. The transported rows use either retained coefficients or signed counts of current incident arrows. Their bit lengths are bounded by the larger of this bound and the original row bit lengths, up to a constant. The resulting chain has at most $n$ deletions and polynomial bit cost.

### Tests after the two reflections

Continue with $u$ a source and $v$ a sink after reflection. Write $x=k'_u$, $y=k'_v$. Suppose no component in the preceding test meets both bundles. Denote by $T$ the union of the components after deletion of $u,v$ that meet $C_u$, by $W$ the analogous union for $C_v$, and by $N$ the remaining components. The transformed rows are

$$F'=x-r^Tk'_T,\qquad G'=y-s^Tk'_W,$$

where $r,s$ are the two bundle multiplicity columns. Here $r$ counts all arrows from $u$ to $T$ whose other endpoint is outside $\operatorname{supp}F$, and $s$ counts all arrows from $W$ to $v$ whose other endpoint is outside $\operatorname{supp}G$. The two signs force both $T,W$ to be met. Reject if either is empty. Write $A$ for the existence of an exceptional on $T\cup\{u\}$ with $F'<0$ meeting $u$, and $D$ for its dual on $W\cup\{v\}$. Both tests are polynomial. On the first side apply the marked-set lemma to $F'$ to take $x=1$. Each component of $T$ is then attached to this line with the full arrow counts out of $u$, which dominate $r$. In an infinite component take a late sincere preprojective $H$ with $r^T[H]\ge2$. For $q$ the total attachment count weighted by $[H]$, the first Kronecker root $[S_u]+q[H]$ works. For finite components apply the Dynkin optimizer with the full attachment counts, dualizing the source case, and objective $-r^T$. The test succeeds exactly when the sum of the gains exceeds one. Use the dual procedure on $W$.

* If $A$ holds and some component of $W$ is adjacent to $u$, join a witness on $T\cup\{u\}$ to a sincere exceptional of that component. All crossings between the chosen supports leave $u$, and their count weighted by the two dimension vectors is positive. A first rank-two root gives both strict signs. Dually $D$ and some adjacency from $T$ to $v$ suffice.
* If $T$ has no edge to $v$, every solution requires $A$. Indeed its restriction to $T\cup\{u\}$ is rigid, and a summand missing $u$ would split off globally because $T$ has no other attachments. One summand has negative $F'$. If $W$ has no edge to $u$, every solution similarly requires $D$.
* If both attachments are absent, one needs $A,D$ and a component of $N$ adjacent to both $u,v$. The last condition follows from connectedness of the support and $u,v$ nonadjacent. For sufficiency, choose witnesses of mark dimension one by the marked-set lemma. Take a sincere exceptional on that component of $N$ together with $u,v$, of dimensions $x,y$ there. Glue $x$ copies of the first witness at $u$ and $y$ copies of the second at $v$. At each gluing the copies give the entire endomorphism algebra on the shared space and the difference map has scalar kernel. There are no further interpiece arrows by the attachment assumptions. The two values are the individual strict values scaled by $x$ and $y$. [Cut-vertex gluing](#gluing-at-a-cut-vertex)

If exactly one attachment is absent, the first two rules together decide feasibility. When both attachments occur and both tests fail, $T$ must be one Dynkin tree with $r$ a single unit at a vertex of mark one. Indeed two components would give two positive gains at mark dimension one by taking an exceptional meeting each bundle and using the first rank-two construction. Two positive entries of $r$ on a connected component, or a higher mark there, would give a gain of at least two by using a sincere highest root. The same argument applies to $W$. This is a necessary restriction on the undecided case.

### Completing the two-reflection test

Continue with the two Dynkin trees in the last case of the preceding subsection. Denote the marked vertices of $T,W$ by $t,w$. In fact $u\to t$ is the sole arrow from $u$ to $T$, and $w\to v$ the sole arrow from $W$ to $v$. Otherwise take a sincere exceptional on the corresponding tree. The total attachment count weighted by its dimensions would be at least two, so the first rank-two construction would pass the relevant side test. Thus the rows are $F'=x-k'_t$ and $G'=y-k'_w$. Write $X_0,Y_0$ for the spaces at $u,v$, of dimensions $x,y$. Use the vertex names also for dimensions in computations.

**Theorem.** In the two-reflection setting the tests above together with the following rules decide feasibility in polynomial bit time. In particular this covers arbitrary neutral regions under the sink, source and normalization hypotheses of “Absorbing neutral regions and reflecting two endpoints”.

1. If the tree path from $t$ to some vertex of $T$ adjacent to $v$ omits a vertex of $T$, accept. Use the dual rule from $w$ towards a vertex of $W$ adjacent to $u$.
2. Otherwise the arms are paths $u\to t\text{ — }\cdots\text{ — }i\xrightarrow{p}v$ and $u\xrightarrow{q} j\text{ — }\cdots\text{ — }w\to v$, with $p,q\ge1$. Each may have just one internal vertex. Read both paths from $u$ to $v$. Call a path *backward somewhere* if some internal edge points towards $u$. Accept precisely when at least one of these conditions holds.
   * The $T$ path is backward somewhere and either $q\ge2$ or $u$ has a neighbor in $N$.
   * The $W$ path is backward somewhere and either $p\ge2$ or $v$ has a neighbor in $N$.

**Contractions used in the constructions.** One may realize a connected subtree as a single vertex of dimension $d$ by putting the same space on its vertices and isomorphisms on all its edges, regardless of their orientations. All endomorphisms on it agree, and its contribution to the Euler norm before counting external arrows is $d^2$. Unused vertices have dimension zero. We use duality throughout by reversing arrows, interchanging $u,v$ and interchanging the arms and the two signs.

**Rule 1.** Take the indicated path in $T$, contract it to $t$ and retain a single extra neighbor $h$ of that path. Contract a path from $w$ to a neighbor of $u$ in $W$ to the single vertex $w$. We have the unit arrows $u\to t,w\to v$, bundles $t\xrightarrow p v$, $u\xrightarrow q w$, $h\xrightarrow r v$ with $p,q\ge1$ and $r\ge0$, and the edge joining $t,h$. Here a bundle is the sum of the arrows attached along its contracted subtree. Take $y=1$ and give $w$ the space $X_0^q$ with the $q$ coordinate inclusions.

* For $t\to h$ set $x=p+q+r$, give $t$ the space $X_0\oplus\mathbf k^p$ and $h$ the space $X_0$. Use the first inclusion and projection on $u\to t\to h$. The $p$ functionals on $t$, $q$ restrictions of the functional on $w$, and $r$ functionals on $h$ restrict to a dual basis of $X_0$. Make the same $p$ functionals on $t$ restrict to a dual basis on its second summand.
* For $h\to t$ set $x=p+q$, give $h$ the space $H=\mathbf k^{p+r}$ and $t$ the space $X_0\oplus H$ with the two summand inclusions. Make the $p+q$ functionals on the $X_0$ copies restrict to a dual basis on $X_0$, and the $p+r$ on the $H$ copies to a dual basis on $H$.

The inclusions and projections force block-diagonal endomorphisms at $t$, and the dual bases force the scalar at $v$ everywhere. The Euler norm is respectively $1+x^2-x(p+q+r)$ or $1+x^2-x(p+q)$, hence one. Both $t>x$ and $w>y$. This proves rule 1. If it never applies, any path used in its first sentence exhausts the tree. Hence each tree is a path with its unique opposite attachment at the far endpoint, as asserted in rule 2.

**Positive cases of rule 2.** Suppose the $T$ path is backward somewhere. Contract on the two sides of one backward edge, giving $u\to t\leftarrow i\xrightarrow{p}v$. One construction extends any representation off $T$ with $y>0$ by taking $i=Y_0^p$ with the $p$ projections to $v$, and $t=X_0\oplus Y_0^p$ with summand inclusions. Every endomorphism extends uniquely and the Euler norm changes by zero, since $i=py$ and $t=x+i$ in dimensions. This gives $t>x$.

* If $q\ge2$, take $x=q,y=1$, contract the other path internally to $w$, and put $X_0^q$ there with the $q$ inclusions. The map to $v$ restricts to a dual basis on the copies. The norm off $T$ is $x^2+1-qx=1$, all endomorphisms are scalar and $w=q^2>1$. Use the extension above.
* Suppose a component of $N$ meets both $u$ and $v$. Take a sincere exceptional on this component together with $u$ and $W$. This subquiver is connected. Let $b$ count the arrows to $v$ weighted by this representation, so $b\ge2$ from $w$ and the connector. Take $b$ copies and put a line at $v$, using the first rank-two construction. Then $w>y=1$. Extend through $T$ as above.
* It remains to handle $q=1$ and a neighbor $z\in N$ of $u$ with no connection of its component to $v$. Use just $z$ with $d\ge1$ arrows $u\to z$. Take $y=p+1$, $Z=\mathbf k^d$ at $z$ and $X_0=Y_0\oplus Z^d$, so $x=y+d^2$. Contract the other path internally to $w$, put $X_0$ there, and use the identity from $u$ and projection to $Y_0$. Use the $d$ projections to $Z$ on $u\to z$. Put $Y_0^p$ at $i$ with the coordinate projections. At $t$ use the quotient of $X_0\oplus Y_0^p$ by the line generated by a vector whose $p+1$ coordinates in $Y_0$ form a basis and whose $d$ coordinates in $Z$ form a basis. Use the induced maps to this quotient. Endomorphisms at $u$ are forced to be the direct sum of the endomorphism at $v$ and $d$ copies of that at $z$. Preserving the indicated line forces both to be the same scalar. The quotient then forces that scalar at $t$. The Euler norm is

$$x^2+y^2+d^2-xy-d^2x-(x+py-1)=1.$$

Here $w=x>y$ and $t=x+py-1>x$. This deals with every neighbor in $N$. Duality gives the other positive cases.

**Negative cases of rule 2.** We use three observations about an exceptional representation.

* Each individual arrow map has full rank by rigid restriction to that arrow, or by projection of the open orbit to its matrix entries. The combined map for any bundle has the analogous full rank when its sources or targets are put together. A plateau of equal dimensions along unit edges therefore has isomorphisms.
* At a vertex with incoming dimension sum smaller than its dimension, the combined outgoing map must be injective. Otherwise a nonzero functional killing the incoming images times a nonzero vector in the outgoing kernel gives an endomorphism supported at that vertex. The same argument applies to an internal plateau by transporting the rank-one map along the isomorphisms. In each use here another nonzero space exists outside the plateau.
* Each neutral component contributes at most zero to the Euler norm when charged its internal terms and all its crossings. The endomorphisms on that component inject into the direct sum of the crossing matrix spaces by the crossing differential with both outside endomorphisms zero. A kernel element would extend by zero to a nonscalar endomorphism. The internal Euler norm is at most the endomorphism dimension. This argument also permits a neutral component meeting both ends.

When both paths point forward throughout, $t>x$ implies that all dimensions from $t$ through $i$ are nondecreasing and $i\le py$. Indeed a first decrease, counting $py$ as the final value, would give a plateau strictly larger than the dimensions on both sides, contradicting the second observation. Thus each square on $T$ is bounded by the outgoing arrow products there. Dually each square on $W$ is bounded by its incoming products. The two remaining products $xt,wy$ strictly cover $x^2,y^2$ together, since $x,y>0$ by the two path bounds. This forces Euler norm at most zero.

If both paths are backward somewhere and both positive conditions fail, $p=q=1$ and no neutral component touches either end. On the resulting simple cycle the Euler norm is half the sum of the squares of the successive dimension jumps. Traversing the $T$ arm forward and the $W$ arm in reverse gives two strictly positive jumps, from $u$ to $t$ and from $v$ to $w$. The negative jumps must balance them. Integrality gives norm at least two.

It remains, up to duality, that the $T$ path has a backward edge, the $W$ path points forward throughout, $q=1$ and $u$ has no neighbor in $N$. The latter arm is a chain of surjections from $X_0$ to $Y_0$. Indeed $w>y$ starts the plateau argument from the right, forcing $x\ge j\ge\cdots\ge w>y$. Each map is then surjective by full rank, including the final map to $v$. Choose a nonzero $z_0\in X_0$ killed at the first strict drop after the initial plateau, transporting the kernel back along the preceding isomorphisms. Any rank-one map at $u$ with image in this line extends along the $W$ arm, by transport on the plateau and zero from the drop onward. Its action at $v$ is zero.

View the other arm in isolation as an ordinary path on positions $0,1,\ldots,h,h+1$, with $u$ at 0, $t$ at 1 and $i$ at $h$. Replace the last $p$ arrows by one map into the formal end $Y_0^p$, of dimension $P=py$. Decompose into interval representations of the oriented path. Any endomorphism zero at the two endpoints extends by zero to the original quiver. In particular each interval meets at least one endpoint, by considering its projection. Since $t>x$, some interval must be $[1,h+1]$.

Suppose a proper prefix $[0,k]$, $k\le h$, occurs. Its last boundary edge must point from $k+1$ to $k$. For $k=0$ full rank on $u\to t$ excludes the prefix. For $k\ge1$ a forward edge would allow a nonzero map from $[1,h+1]$ to $[0,k]$ equal to the identity on the overlap and zero elsewhere. This commutes at the left boundary because $0\to1$ points into the overlap, and at the right boundary because the edge points out. Its two endpoint actions are zero, a contradiction. Now take a shortest proper prefix. It maps to every interval containing $0$ by the identity on that prefix, because the next edge points back into it. Consequently there is a path endomorphism whose only source summand is this prefix, whose value on its first line is $z_0$, and whose action at $Y_0^p$ is zero. Its rank-one action at $u$ extends along $W$ as above, and the zero action at $v$ extends by zero over $N$. This contradicts exceptionality. Here $P>0$ since the interval $[1,h+1]$ occurs.

Thus all $x$ intervals meeting $0$ are full. There are $P-x$ shorter intervals ending at $h+1$, with $P>x$. The endomorphism dimension of this formal path is at most

$$x^2+(P-x)^2+x(P-x).$$

Indeed each Hom space between intervals has dimension at most one, since a map is constant on their overlap. Between a full interval and a proper suffix, the edge just before the suffix kills one of the two directions. If it points into the suffix, a map from the full interval to the suffix must vanish there. If it points out, the reverse map must vanish. This gives the single cross term. The Euler norm of the formal path is at most this endomorphism dimension. Subtracting $x^2+P^2$ bounds the internal squares less all arrow products on the $T$ arm by $-xP<-x^2$. The corresponding contribution on $W$ is at most $-y^2$, since all its maps are surjections and the incoming products cover the internal squares with the final product $wy$ left over. Including the two endpoint squares and the neutral bound contradicts norm one.

This proves the rule. All constructions use tree paths, adjacency tests, the preceding polynomial side tests and integer arithmetic on the input multiplicities. The formula decides existence without enumerating neutral subsets or dimension vectors. $\square$

### Polynomial decision with disjoint positive supports

**Theorem.** Let $Q$ be a finite acyclic quiver with integer rows $F,G$ satisfying (C), and suppose

$$I=\{i:F_i>0\},\quad A=\{i:F_i<0\},\quad J=\{i:G_i>0\},\quad B=\{i:G_i<0\},\qquad I\cap J=\varnothing.$$

Existence of an exceptional $K$ with $F(K),G(K)<0$ is decidable in polynomial bit time. This includes the normalized disjoint rows in all orientations, with arbitrary neutral vertices. The procedure uses one chain of at most $2n$ reductions per input component of rank $n$.

**Conventions.** Recompute the four sets after each change. Duality reverses all arrows and exchanges $F,G$. Work separately in the original connected components, taking the disjunction, since an indecomposable has connected support. Every subsequent reduction preserves connectedness. In this proof (C) reads

$$m_{ij}\ge [F_i]_+[-F_j]_++[-G_i]_+[G_j]_+\qquad(i\ne j).$$

It supplies all the hereditary hypotheses used by the one-sign, structure, and cut-vertex tests. Indeed one can realize the rows anew in every state. When the negative supports are disjoint, reserve the indicated numbers of arrows independently for the two products. Replace those for the first product by $F_i$ arrows $i\to x$ for each $i\in I$ and $-F_j$ arrows $x\to j$ for each $j\in A$. Replace the second family by $-G_i$ arrows $i\to y$ for $i\in B$ and $G_j$ arrows $y\to j$ for $j\in J$. In a topological ordering each required predecessor set lies before the corresponding successor set, so both new vertices can be inserted, with no edge between them. Contracting the two nonadjacent simples gives exactly $Q,F,G$. The arguments about their Euler rows use exceptionality and perpendicularity, which hold in this realization. [Contraction](#a-rank-test-for-simple-endpoints) · [One-sign test](#one-strict-inequality-with-prescribed-support-and-the-bridge-test)

**Initial tests at every ordinary state.** Reject if $A$ or $B$ is empty. Accept on $A\cap B\ne\varnothing$ by the corresponding simple. If both $I\cap B$ and $A\cap J$ are nonempty, accept precisely if $A\setminus J$ or $B\setminus I$ is nonempty. This is the rank test for simple endpoints applied to the realization just given. Its proof on the contracted quiver only uses the two arrow lower bounds added in (C). In particular it permits several overlaps in either direction. [Rank test](#a-rank-test-for-simple-endpoints)

On $Q-J$ test for an $F$-negative exceptional meeting $B$, and on $Q-I$ test for a $G$-negative exceptional meeting $A$. Meeting a set means meeting at least one of its vertices, so use a union of one-sign calls. Accept on success by extension by zero, since the opposite row has no positive entries left. If either $I$ or $J$ is empty these tests are exhaustive, so reject on failure.

**Disjoint rows.** Suppose both opposite-sign intersections are empty. In $Q-I-J$ let $T$ be the union of components meeting $A$, and $W$ the union of components meeting $B$. They are disjoint by failure of the deletion tests, since a common component admits a sincere exceptional. Put $H=Q_0\setminus(I\cup J\cup T\cup W)$. Each of $I,J$ has an all-or-none activity test. For $I$ compute $F$-activity in $Q-J$. If any $i\in I$ is inactive, the structure theorem makes all of $I$ inactive. Otherwise every vertex of the component containing $I$ is active by the boundary lemma, since every inactive neighbor of an active vertex would have to be positive. All of $I$ and $A$ are in this one component by (C). In particular in the active case $I$ has no edge to $W$, by failure of the deletion test. Apply the dual statements to $J$ in $Q-I$. [Structure on one side](#structure-and-decision-on-a-directed-cut) · [Boundary lemma](#active-supports-and-several-crossing-arrows)

If exactly one set is active, say $I$, reject. In fact, restricting a solution to $Q-I$ would give a rigid module with negative $G$ and hence a negative indecomposable summand. Since $J$ is inactive this summand lies in $W$. The absence of edges from $I$ to $W$ in either direction makes the summand split off globally. The solution must also meet $A$, which lies outside $W$. This contradicts indecomposability.

If both are active, accept. Here are the details ensuring that the witnesses can be joined even with mixed arrow directions. Call $i\in I$ preferred if $T\cup\{i\}$ admits an $F$-negative exceptional meeting $i$. At least one preferred vertex exists. If there is an arrow $T\to i$, its tail is active already on $T$ by sincerity on the relevant component. Successor closure on $T\cup\{i\}$ then gives the assertion. Otherwise $T$ is successor closed in $Q-J$. Choose a negative exceptional there meeting $I$, and apply the dual capacity lemma on the intersection of its support with $T$. It gives a negative exceptional on this intersection plus a single outside vertex meeting that vertex. The latter must be in $I$, since it has to attach to $T$ and there are no edges from $H$ or $W$ to $T$ in either direction. Fix one preferred $i_0$. For each nonpreferred $i$, the structure theorem on $T\cup\{i,i_0\}$ makes $i$ active there, since inactivity would make $i_0$ inactive too. Thus a witness at $i$ uses at most the additional positive vertex $i_0$. Use the dual construction on $W,J$. [Capacity lemma](#a-capacity-bound-and-the-fixed-exterior-decision-with-cycles)

Choose an undirected path from $I$ to $J$ with interior in $H$. Such paths exist by connectedness, since $T$ attaches only to $I$ and $W$ only to $J$. First minimize the number of nonpreferred endpoints and then the length. These choices use ordinary shortest paths for each endpoint pair. Take the witnesses just constructed at its endpoints, using only that positive vertex at each preferred endpoint. Each additional positive vertex in the supports is preferred. An edge from such an additional vertex to an interior vertex or to the opposite support would give a path with fewer nonpreferred ends, using the corresponding subpath or just the edge. Here we use the absence of $I$–$W$ and $J$–$T$ edges, and if the edge joins two additional vertices both new ends are preferred. There are no edges from $T,W$ to $H$. Minimal length rules out chords between path vertices. Thus between successive pieces, namely the two endpoint witnesses and the interior simples in order, there is a single nonempty bundle in one direction, with no other interpiece edges. Join them successively by the first rank-two construction on disjoint supports. The resulting exceptional class is a positive combination of these classes and has both strict signs. This proves acceptance.

If both sets are inactive, the two sides are normalized. We have $A=\{u\},B=\{v\}$ with coefficients $-1$, and $m_{iu}=F_i$ for $i\in I$, $m_{vj}=G_j$ for $j\in J$. Accept if $u,v$ are adjacent. If $u$ is a sink and $v$ a source, use the complete two-reflection test as a terminal decision. Otherwise, by duality choose $u$ with an outgoing arrow. An extra input to $u$ gives the terminal one-sign bypass test. With prescribed inputs alone, compose through $u$ and restart. This is one deletion. [Two reflections](#absorbing-neutral-regions-and-reflecting-two-endpoints) · [Side tests](#tests-after-the-two-reflections) · [Completion](#completing-the-two-reflection-test) · [Bypass test](#bypassing-a-vertex-with-both-kinds-of-incidence) · [Composition](#composing-through-an-endpoint-with-prescribed-inputs)

**One direction of overlap.** By duality take $I\cap B\ne\varnothing$ and $A\cap J=\varnothing$. On $Q-J$ each member of $I\cap B$ is inactive for $F$ by the initial tests. The structure theorem there gives $A=\{u\}$, $F_u=-1$, $G_u=0$, and $m_{iu}=F_i$ for every $i\in I$. Here $I\cap J=\varnothing$ ensures all these vertices were retained. Every $r\in I\cap B$ points to $u$.

If $u$ has an outgoing arrow, prescribed inputs alone give the same deletion and restart. With any extra input, accept. To verify this, bypass $u$ by making its combined incoming map an isomorphism. The transformed first row is the negative extra sum. If the one-sign test on the bypass failed to find a $G$-negative witness meeting its support, each extra input vertex would be inactive. Every out-neighbor $z$ of $u$ would be inactive by predecessor closure, using a shortcut from that extra input. But $r\to z$ from an active $r\in I\cap B$ then forces $G_z>0$. The dual structure theorem for $G$ gives $B=\{r\}$, $G_r=-1$ and exactly $G_z$ arrows $r\to z$ on the bypass. The original (C) already required $G_z$ such arrows, and the shortcut adds at least one more. This proves the assertion.

**Sink and its pending step.** We are left with $u$ a sink in the one-direction case. Reflect it once. With the same labels for the new coordinates, the new row is

$$F'(k)=k_u-\sum_{i\ne u}(m_{iu}-[F_i]_+)k_i,$$

where the counts on the right precede reflection. The new positive support is $\{u\}$ and $G$ stays unchanged. This is an equivalence since the reflected simple has zero $G$, and the reflection functor transports all other indecomposables with their Euler norms and endomorphisms. The new arrows from $u$ supply (C) for $F'$, and the contribution from $G$ uses only arrows away from $u$. Thus the rows remain in the invariant family. Write $A'$ for the new negative set. Reject if it is empty and accept if it meets $B$. Test on $Q-u$ for a $G$-negative exceptional meeting $A'$ and accept on success.

If no component of $Q-u$ contains vertices of both $A'$ and $B$, use the cut-vertex criterion at $u$. Indeed all components carrying $A'$ have $G$ identically zero since each $G$-positive vertex is adjacent to every $G$-negative vertex by (C). All other components have $F'$ identically zero. This is a terminal decision. [Cut-vertex criterion](#gluing-at-a-cut-vertex)

Otherwise a path in $Q-u$ from a $G$-inactive member of $A'$ to an active member of $B$ crosses an activity boundary. It supplies an inactive positive vertex. The dual structure theorem gives $B=\{v\}$, $G_v=-1$ and $m_{vj}=G_j$ for every $j\in J$. Thus $v$ was the original overlapping vertex, and reflection has produced the incoming arrow $u\to v$. Also $F'_v=0$.

If $v$ has any additional output beyond $J$, bypass it by making its combined outgoing map an isomorphism. Test for an $F'$-negative exceptional meeting the extra outputs. Success lifts since $G$ becomes the negative extra sum. On failure each extra output is inactive. Each old in-neighbor of $v$, including $u$, has a shortcut to an extra output, so is inactive by successor closure. The structure theorem at $u$ now gives a unique negative vertex $a$ of $F'$, with coefficient $-1$. The only active neighbor of $u$ is $a$, joined by exactly one arrow. If any out-neighbor of $v$ were active, the shortcut from $u$ would force it to be $a$. But (C) already gave an arrow $u\to a$ before the shortcut. Thus all neighbors of $v$ are inactive. The active region is successor closed also before the bypass, as all changed incidences avoid it. A solution would meet this region at $a$ and its exterior at $v$. Dual capacity on the region intersected with the support gives a negative exceptional meeting one exterior vertex. It must attach to the region, hence differs from $v$ and remains active on the bypass, a contradiction. Reject on failure.

If all outputs are prescribed, use the prescribed-output deletion at $v$ and restart. The new $G$-row has the same positive coefficients and is strictly negative at $u$ because of $u\to v$. Thus either the two-direction test applies or $I\cap B$ persists in the same direction.

**Termination and bits.** Use measure $2|Q_0|$ at ordinary states and $2|Q_0|-1$ in the pending state immediately after the one-direction reflection. Its only nonterminal successor deletes a vertex. All ordinary-to-ordinary moves also delete a vertex. The dual rules obey the same measure. The two-reflection criterion, including its reflections, is a terminal subroutine. Hence there are at most $2n$ nonterminal moves.

Every prescribed deletion keeps the positive support and coefficients of the row being changed. The other row is unchanged. A reflection replaces one positive set by a singleton with coefficient one and leaves the other row alone. Thus common positives never arise. Put $M=\max(1,\max_i [F_i]_+,\max_i [G_i]_+)$ at input and let $B_0$ be the maximum of $M$, the initial arrow multiplicities and all initial absolute row entries. A deletion creates at most $M$ times the current maximum multiplicity in shortcuts at a given ordered pair, since one bundle has the prescribed positive coefficient. A reflection preserves the maximum multiplicity, and the transformed negative coefficients are bounded by the old incident counts. Thus all ordinary and pending entries are bounded by $B_0(1+M)^n$. A terminal bypass can at most add the square of this bound to it. The bit length is polynomial. There are polynomially many graph operations and one-sign calls per move and all terminal subroutines have polynomial bit cost. This proves the theorem. $\square$

### Polynomial decision under (C) with arbitrary overlaps

**Theorem.** For a finite acyclic quiver and two integer rows satisfying (C), existence of an exceptional module with both row values strictly negative is decidable in polynomial bit time. The two rows may share positive vertices. In particular this decides the common-cluster two-comparison test for compatible Hom-orthogonal regular endpoints that are simples in one ambient acyclic presentation. [Two-comparison criterion](#two-hom-comparisons-in-a-common-cluster) · [Multiplicity hypothesis](#multiplicity-hypothesis)

**Proof.** Keep $I,A,J,B$ for the positive and negative supports of $F,G$ in that order. The realization by insertion of $x,y$ works also when $I\cap J$ is nonempty. In an original topological order, (C) puts every member of $I$ before every member of $A$ and every member of $B$ before every member of $J$. Thus we can put $x$ after $I$ and before $A$, and $y$ after $B$ and before $J$. In particular each $h\in I\cap J$ lies between $y$ and $x$. There is no edge required between $x$ and $y$. The separate reservations of arrows in the two products of (C) give the claimed contraction even when an ordered pair contributes to both products. This justifies using the preceding one-sign and structure tests, including on full subquivers.

Work componentwise. Whenever $I\cap J$ is empty, use the [disjoint-positive theorem](#polynomial-decision-with-disjoint-positive-supports). Otherwise perform its initial tests. In detail, reject if either negative support is empty, accept if they intersect, and use the rank test if both opposite-sign intersections are nonempty. Accept also if $Q-J$ has an $F$-negative exceptional meeting $B$ or $Q-I$ has a $G$-negative exceptional meeting $A$. After failure of these tests fix any $h\in I\cap J$.

**Gluing or a unit negative coefficient.** We claim that one can now accept or, up to duality, choose $u$ with $A=\{u\}$, $F_u=-1$ and $G_u=0$.

* If $I\cap B$ is nonempty and $A\cap J$ is empty, any $r\in I\cap B$ is a positive inactive vertex for $F$ on $Q-J$. That subquiver retains every member of $A$. The structure theorem gives the claim, since $u$ lies outside both $B$ and $J$. Use duality in the other direction of overlap. This argument concerns the negative support and makes no equality assumption on the incoming multiplicities from deleted common positives.
* Otherwise both opposite-sign intersections are empty. In $Q-(I\cup J)$ take $T,W$ to be the respective unions of components meeting $A,B$. If a component occurs in both, a sincere exceptional there has both signs. For disjoint $T,W$ test $F$-activity of $h$ on $T\cup\{h\}$ and $G$-activity of $h$ on $W\cup\{h\}$. Inactivity in either test gives the claimed unit negative coefficient by the structure theorem or its dual. All negative vertices of the corresponding row occur in that test.

If both activity tests pass, choose by the marked-vertex lemma exceptional witnesses $U$ on $T\cup\{h\}$ and $V$ on $W\cup\{h\}$ with $\dim U_h=\dim V_h=1$. Identify the two lines and extend by zero elsewhere. There are no arrows between $T$ and $W$, so an endomorphism of the resulting $K$ is a pair of scalars agreeing on the common line. Its Euler norm is $1+1-1=1$. Thus $K$ is exceptional. Since $F|_W=0$ and $G|_T=0$, the values are $F(K)=F(U)<0$ and $G(K)=G(V)<0$. In particular each value counts the shared coordinate just once. Accept. [Structure theorem](#structure-and-decision-on-a-directed-cut) · [Marked-vertex lemma](#gluing-at-a-cut-vertex)

**Reduction at $u$.** With the distinguished $u$ chosen above, put $d_i=m_{iu}-[F_i]_+$ for $i\ne u$. These integers are nonnegative by (C), including at common positives. Write $D=\{i:d_i>0\}$.

1. If $D$ is empty, $F$ is the full incoming sum minus the coordinate of $u$. Use [composition through the endpoint](#composing-through-an-endpoint-with-prescribed-inputs) and restart on the bypass, rejecting if $u$ is a sink since the outgoing sum is then zero. The bypass retains (C) and the positive coefficients of both rows.
2. If $D$ is nonempty and $u$ is a sink, reflect at $u$. The first row becomes $F'(k)=k_u-\sum_{i\ne u} d_i k_i$ in the new coordinates and the second stays $G$. The simple at $u$ has second value zero on either side, so reflection gives an equivalence for feasibility. The reversed arrows from $u$ supply the first product in (C), and all arrows needed for the second product avoid $u$. Since $G_u=0$, the positive supports are now disjoint. Invoke the preceding theorem once and return its answer.
3. If $D$ is nonempty and $u$ has an outgoing arrow, bypass $u$ and test for a $G$-negative exceptional meeting $D$. Return the result of that test.

To verify step 3, lift by the combined incoming isomorphism. The first value becomes $-\sum_i d_i k_i$, proving sufficiency. The second row on the bypass is inherited, and (C) holds there with first row $-d$. Suppose the test fails. All members of $D$ are inactive for $G$ there. Each old out-neighbor $z$ has an incoming shortcut from a member of $D$, so is inactive by predecessor closure. If an old in-neighbor $r$ were active, the shortcut $r\to z$ would imply $G_z>0$ by the boundary lemma. The dual structure theorem on the bypass would then force $r$ to be the unique negative vertex of $G$, with $G_r=-1$ and exactly $G_z$ arrows $r\to z$. But the original quiver already had at least $G_z$ such arrows by (C), before adding the shortcut. This contradiction shows that all former neighbors of $u$ are inactive.

Now the active region of the bypass is predecessor closed also in the original quiver, with identical incident arrows. A solution would meet it at a negative vertex of $G$ and meet its exterior at $u$. Apply the capacity lemma on the intersection of the region with the support of that solution. The resulting $G$-negative exceptional meets a single exterior vertex. That vertex must attach to the region by connectedness and nonnegativity of $G$ outside. Hence it differs from $u$, and the exceptional survives unchanged on the bypass, contradicting inactivity there. This proves necessity. [Capacity lemma](#a-capacity-bound-and-the-fixed-exterior-decision-with-cycles)

**Cost.** Each restart in step 1 removes one vertex. Each step 2 clears all common positives and transfers control permanently to the disjoint-positive procedure. Step 3 is terminal. There are at most $n$ deletions across the two procedures and at most one extra reflection before the transfer. With $M,B_0$ as in the preceding theorem the same entry bound $B_0(1+M)^n$ holds, since each nonterminal bypass multiplies one incident bundle by a prescribed positive coefficient and reflection does not increase the bound. A terminal bypass may add its square. Each stage uses polynomially many graph operations and one-sign calls on matrices of polynomial bit length. This proves the assertion. $\square$

**Scope of item 19.** Test (C) in the supplied hereditary presentation, or componentwise after discarding components with an empty negative support. On components satisfying it the theorem decides the two-sign problem directly, including instances with independent separators and arbitrary orientations. It requires no enumeration of the choices of summand types, multiplicities or residual modules in the crossed-side criterion. It covers in particular the contraction presentation for two nonadjacent simple endpoints.

For general endpoints the transjective search can leave a regular case. Wing removal reduces rank when an endpoint has larger quasi-length. The connected five-arrow and nineteen-arrow examples already have quasi-simple endpoints and violate (C) under every ambient section change. The former has an explicit witness and the latter is excluded by incompatible linear inequalities. Thus these examples exhibit a limitation of (C) with known decisions. The general remaining two-sign question concerns regular solutions on components failing (C) after the available tests and reductions. For such components the crossed-side criterion still quantifies over the side data. Its scope depends on a separator, while (C) depends on arrow counts. The further problems of longer compatible-map paths and of comparison paths through arbitrary mutation words also remain. [Transjective search](#simultaneous-strict-inequalities-on-transjective-modules) · [Wing removal](#removing-a-wing-of-a-nonsimple-regular-endpoint) · [Connected examples](#a-connected-obstruction-to-c-with-quasi-simple-endpoints) · [Crossed-side choices](#exterior-and-support-choices-in-the-two-sign-test)

### Where the multiplicity bound can fail

Return to the inherited rows on $\mathcal H={}^\perp X\cap Y^\perp$ of the [two-comparison proposition](#two-hom-comparisons-in-a-common-cluster), with $X,Y$ orthogonal in both directions. Write $U_i$ for the simples of $\mathcal H$. Sources and sinks refer to its own quiver, with isolated vertices counted as both.

**Localization.** If the ordered pair $(i,j)$ violates (C), at least one of the following holds.

* $F_i>0$ and the evaluation $X^{F_i}\to U_i$ is epic. Then $i$ is a source.
* $G_j>0$ and the coevaluation $U_j\to Y^{G_j}$ is monic. Then $j$ is a sink.

This includes violations at pairs with $m_{ij}=0$. In particular deleting the sources with positive $F$ and the sinks with positive $G$ leaves a full subquiver satisfying (C).

**Proof.** Write $p=[F_i]_+$ and $q=[G_j]_+$. By the exceptional-pair dichotomy these are the dimensions of $\operatorname{Hom}(X,U_i)$ and $\operatorname{Hom}(U_j,Y)$. If $p>0$ and the evaluation is epic, then for every $D\in\mathcal H$ heredity gives a surjection from $\operatorname{Ext}^1(D,X^p)=0$ to $\operatorname{Ext}^1(D,U_i)$. Thus $U_i$ is injective. Dually a monic coevaluation with $q>0$ makes $U_j$ projective. The simple injectives are precisely at sources, and the simple projectives at sinks.

In the remaining case the evaluation is monic and the coevaluation epic, including zero multiplicities. Pullback and pushout give a surjection

$$\operatorname{Ext}^1(U_i,U_j)\longrightarrow
\operatorname{Ext}^1(X^p,U_j)\oplus\operatorname{Ext}^1(U_i,Y^q).$$

Indeed prescribe the second component by heredity. With $J=\ker(U_j\to Y^q)$ the correction of the first component lifts through $\operatorname{Ext}^1(X^p,J)$ by $\operatorname{Ext}^1(X,Y)=0$ and then through $\operatorname{Ext}^1(U_i,J)$ by heredity. The correction pushes to zero in the second component. The source has dimension $m_{ij}$ by extension closure. The target has dimension $p[-F_j]_+ + [-G_i]_+q$ by the same dichotomy. This proves (C) at the pair. $\square$

**A polynomial exclusion by restriction.** For any two rows put $D=\{i:F_i<0\text{ or }G_i<0\}$. Restricting a feasible dimension vector to $D$ preserves the two strict inequalities, since the omitted coordinates contribute nonnegatively to both. Restricting the representation preserves rigidity by projection of the change-of-basis differential. Thus the restricted dimension is nonzero and has **strictly positive** Euler norm, equal to its endomorphism dimension.

Generate the extreme rays of the pointed cone

$$\mathcal P=\{x\ge0:F_D x\le0,\ G_D x\le0\}.$$

A ray has support size at most three. On its positive support the active row equations have a one-dimensional common kernel, since otherwise perturbation in both directions preserves positivity and the inactive strict inequalities. Enumerate unit vectors, kernels of single row equations on pairs, and kernels of the two independent equations on triples by two-by-two minors. Keep only positive vectors on the specified support satisfying the two weak inequalities, scaled to primitive integral representatives. This gives $O(|D|^3)$ rays of polynomial bit length. If either row vanishes on every ray, reject. Otherwise the sum of all rays satisfies both strict inequalities, deciding real linear feasibility. Finally reject if every two listed rays $x,y$, allowing $x=y$, satisfy

$$ x^T(E_D+E_D^T)y\le0. $$

Indeed the Euler norm is then nonpositive on every nonnegative linear combination, hence throughout $\mathcal P$. This obstruction uses only the necessary norm bound for the restriction.

**A nonempty wedge with negative Euler norm.** In the nineteen-arrow example interchange the endpoints, keeping the ambient quiver. Now $X=(0,3,1,0)$ and $Y=(0,1,0,1)$. Perpendicularity gives $w_2=6w_0$ and $w_1=3w_2$. In fact the perpendicular category is the nineteen-arrow category in coordinates $a=w_0,b=w_3$. The three maps $1\to2$ combine to an isomorphism $W_1\to W_2^3$ by $\operatorname{Hom}(Y,W)=0$ and equal dimensions. The two maps $0\to1$ then have six components to $W_2$. The condition $\operatorname{Hom}(W,X)=0$ says that these components span $W_2$, since such a morphism is specified by a functional on $W_2$ killing their images. Thus $W_0^6\to W_2$ is also an isomorphism. The maps $0\to3$ and $1\to3$ give nineteen free blocks from $W_0$ to $W_3$, and the two isomorphisms reconstruct the entire representation and its morphisms. The rows on $(a,18a,6a,b)$ become $F=(6,-3)$ and $G=(-3,1)$. The strict wedge is $2<b/a<3$. The Euler norm $a^2+b^2-19ab$ is negative throughout this wedge. The required arrow count is $21$. Reflecting the source transforms the rows to $(-6,111)$ and $(3,-56)$ and raises the required count on the reversed arrow to $834$. [Original endpoint order](#a-connected-obstruction-to-c-with-quasi-simple-endpoints)

The [classification checker](checks/p11_nonC_classify.py) uses the generator in [the fixed-pair comparison](checks/p11_fixed_compare.py), at (seed, qualifying inputs, ambient rank) equal to $(843,180,4),(713,120,5),(718,90,6)$. For each ordered pair of compatible Hom-orthogonal regular labels it computes the two-sided hereditary presentation and retains every violation of (C). Among the resulting 122 instances, 28 fail linear feasibility, 32 more fail the Euler test, and the others admit exceptional witnesses on one, two and three vertices in 26, 32 and 4 cases respectively. The three-vertex witnesses have Euler norm one and a change-of-basis differential of full row rank at a specialization modulo $1000003$. Each surviving maximal minor certifies a nonzero polynomial over the rationals. The smaller supports use the [rank-two test](#testing-supports-of-size-at-most-two).

### Branches at an independent separator

Consider the arrows

$$a\to v\to e,\qquad w\xrightarrow{q}e,\qquad a\to t_j\xrightarrow{m_j}w\quad(1\le j\le k),$$

with $k,q,m_j\ge1$, separator $\{v,w\}$, and signs $F=a-v$, $G=qe-w$. Vertex letters also denote dimensions. On the first side the only negative indecomposable is $S_v$, since a complement of the incoming image at the sink $v$ splits off. Dually on the second side the only negative indecomposable is $S_w$.

**Threshold.** Feasibility is equivalent to $\sum m_j^2\ge2$. In fact every subset $J$ with $M=\sum_{j\in J}m_j^2\ge2$ works. Take $a=0$, $v=e=1$, $t_j=q m_j$ on $J$ and zero elsewhere, and $w=qM$. Use the identity on $v\to e$ and identify the space at $w$ with the direct sum of $m_j$ copies of each selected space at $t_j$. Use the summand inclusions and choose the $q$ maps to $e$ so that the $q m_j$ functionals on each $t_j$ form a dual basis. This forces scalar endomorphisms. The squares at the $t_j$ sum to $q^2M=qw$, and the products on the bundles into $w$ sum to $w^2$, giving Euler norm one.

Conversely any solution has $a<v\le e$ by the rank-one test at $v$. At $w$ the incoming map must be onto since $w>qe$. With a lone unit branch this requires $t_1\ge w$. The map $t_1\to w$ must be an isomorphism, since otherwise $t_1>w>a$ gives a rank-one obstruction at $t_1$. An endomorphism supported on these two identified spaces can now kill the image from $a$ and map into the nonzero common kernel of the $q$ maps to $e$. This excludes a solution.

The signs arise by subdividing $a\to v$ via $x$ and replacing $w\xrightarrow q e$ by $w\to y\xrightarrow q e$. The underlying ambient unit cycle for one unit branch is affine and the two interior simples $S_x,S_y$ have zero defect. They stay regular upon adding arrows and adjoining vertices while preserving acyclicity and connectedness. Indeed for the original Euler matrix $E$, the series $h=(E+zE^T)^{-1}E u$ for a regular simple column $u$ has coefficients the forward translates and constant term $u$. Extend by zero on new vertices and initially give the new vertices just the identity Euler block. Write $E'=E-D$ for the enlargement, $D\ge0$, and let $h'$ be the new series. Then

$$h'-h=(E'+zE'^T)^{-1}\big(D(h-u)+zD^T h\big)$$

is coefficientwise nonnegative by the slice series proof. The opposite quiver gives the inverse translates. Contraction at $x,y$ gives the stated rows. [One-sign and slice series](#one-strict-inequality-with-prescribed-support-and-the-bridge-test)

**Nonunique early sets.** For $q=1$ and all $m_j=2$, exactly $k$ solutions minimize total dimension. Each has $(a,v,e,w)=(0,1,1,4)$ with one $t_j=2$ and all others zero. Its first side is $S_v\oplus P_{t_j}^2$. Indeed the threshold construction realizes each choice. Conversely for total at most eight, $a<v\le e<w$ and $2\sum_jt_j\ge w$ imply $a=0$ and $w\le4$. If $w=4$, these bounds force $v=e=1$ and $\sum t_j=2$, and the Euler norm requires $\sum t_j^2=4$. If $w=3$, then $e=1$ or 2. For $e=1$, $2\le\sum t_j\le3$ and the norm requires $\sum t_j(6-t_j)=6$, whereas the left hand side is at least eight. For $e=2$ only $v=1,\sum t_j=2$ is possible, with the same left hand side required to equal five. Finally $w=2$ forces $v=e=1$ and $\sum t_j(4-t_j)=2$ with $\sum t_j\le4$, impossible. [Small cases](checks/p11_early_nonunique_check.py)

**Two neutral types can be necessary.** Take two unit branches and $q=1$. Both $t_1,t_2$ are positive in every solution by the lone-branch obstruction. On the first side the map $a\to v$ is injective by rigid restriction, so split off $S_v^{v-a}$. The rest has the identity at $a\to v$ after identification of spaces. Thus each of its indecomposable summands has $F=0$. Suppose this rest were $Z^n$ for one exceptional $Z$. The full Euler norm equation gives

$$n^2-1=v(e-v+a)+e(w-e).$$

For $a>0$ the right hand side is at least $va>a^2\ge n^2$. For $a=0$ the only possible $Z$ is the full interval on $t_1\to w\leftarrow t_2$, so $t_1=t_2=w$. Their two square contributions cancel the two branch products. Norm one on the remaining type A path $v\to e\leftarrow w$ is impossible with $w>e\ge v>0$ by the interval root list. The threshold witness has exactly the two neutral types $P_{t_1},P_{t_2}$. [Direct enumeration](checks/p11_twofiller_check.py)

**Larger targets.** Keep $a<v$ and ask for $w>Te$ with an arbitrary nonnegative target $T$, keeping the quiver fixed. If $\sum m_j^2\ge4$, the star on $w,t_1,\ldots,t_k$ has infinite type, as seen by evaluating the Euler norm at $w=2,t_j=m_j$. For a late preprojective $U$ with $u=\dim U_w$ arbitrarily large, take the interval $V$ on $v\to e$. The pair has $qu$ extensions from $U$ to $V$ and none back, so $qu[U]+[V]$ gives $w=qu^2,e=v=1,a=0$. Every target is attained. [Threshold checks](checks/p11_threshold_check.py)

For two unit branches the sharp maximum under $a<v$ is $w/e=2q$, attained by the threshold construction. Suppose $w>2qe$. As before $a<v\le e$, and both maps to $w$ from the $t_j$ are injective since $t_j>w$ would give a rank-one obstruction. Identify their images with spaces $T_j$ spanning the space at $w$. At least one, say $T_i$, has dimension greater than $qe$. If $w-\dim T_j>a$ for the other index, choose a nonzero functional at $w$ killing $T_j$ and the image from $a$ through $T_i$. Choose a nonzero vector of $T_i$ in the common outgoing kernel. The resulting rank-one map preserves both branch images and induces maps on the two $t$ spaces killing the inputs from $a$. This contradicts scalar endomorphisms. Thus $t_j\ge w-a>qe$ and by symmetry both $t_i\ge w-a$.

Put $s_i=w-t_i$ and $b=w-s_1-s_2=\dim(T_1\cap T_2)$. We have $b\le qe$, since otherwise a nonzero common kernel vector in the intersection and a functional killing both inputs from $a$ give the same contradiction, using $w>2a$. Thus $2a>qe$, forcing $q=1$ and $a<e<2a$. Write $C=a^2+v^2+e^2-av-ve\le a^2+e^2-ae$. The Euler norm is

$$C+w(b-2a-qe)+\sum_i s_i(a+s_i)\le C+b(w-2a)-qew\le C-2aqe<0.$$

The last inequality uses $a^2+e^2-3ae<0$ on the stated interval. This proves the bound. [Two-branch checks](checks/p11_twobranch_bound_check.py)

### A case where the unique solution in the perpendicular category is regular

Use the unit path $0\to1\to2\to3\to4$ with three additional arrows $0\to4$. Take $X=S_1$ and $Y=S_3$. These simples are Hom-orthogonal and compatible. Orthogonality to $X$ on the left means that the map $0\to1$ of the representation is invertible, since the dual of its cokernel is $\operatorname{Hom}(K,S_1)$ and $\chi(K,S_1)=k_1-k_0$ for $k_i=\dim K_i$. Orthogonality to $Y$ on the right likewise means that $3\to4$ is invertible. Identifying the spaces along these isomorphisms gives the category of the unit path $0\to2\to4$ with three additional arrows $0\to4$. Inserting identity maps gives the inverse equivalence.

The required inequalities become $k_2>k_0$ and $k_2>k_4$. In this smaller category the first gives a surjection $K\to S_2$ by taking a functional annihilating the image of $0\to2$. The second gives an injection $S_2\to K$ from the kernel of $2\to4$. For exceptional $K$, the injection gives $\operatorname{Ext}^1(S_2,K)=0$ and the surjection gives $\operatorname{Ext}^1(K,S_2)=0$, by heredity. The two maps and acyclicity of the endomorphism quiver of the rigid sum force $K\cong S_2$. This simple does meet both inequalities and gives $a=b=1$.

The interior simples are regular in each of these two wild quivers. To see this for the unit path numbered $0,\ldots,m$ with three extra arrows $0\to m$ ($m=2,4$), put $y=\Phi x$ and use $Ey=-E^Tx$. Then

$$y_m=3x_0+x_{m-1}-x_m,\qquad y_i=3x_0+x_{i-1}-x_m\quad(1\le i<m),\qquad y_0=12x_0+3x_{m-1}-4x_m.$$

The cone $x\ge0$, $x_0\ge x_m$ contains all interior unit vectors and is forward invariant, since $y_0-y_m=9x_0+2x_{m-1}-3x_m\ge0$. Reversing the numbering conjugates $\Phi$ to its inverse, giving nonnegativity for negative powers too. This proves regularity. Thus already in a rank-three perpendicular category every translate of every indecomposable projective or injective misses the unique solution.

### The necessary support can be arbitrarily large

**Proposition.** For every $m\ge1$ there are compatible Hom-orthogonal regular variables with a unique exceptional solution of the two strict inequalities. The solution uses at least $m$ perpendicular simples in every ambient hereditary section obtained by source and sink changes.

**Proof.** Take the directed unit path $0\to1\to\cdots\to m+3$ with three additional arrows $0\to m+3$. Use $X=S_1$ and $Y=S_{m+2}$, obtained together by mutating their two nonadjacent labels in the acyclic seed. The cone calculation for the interior simples above applies to every path length, since the displayed coordinate formulas use only the end vertices and the immediate predecessor of each interior vertex. Thus all interior simples are regular. The all-ones vector has negative Euler norm, giving wild type.

In $\mathcal H={}^\perp X\cap Y^\perp$ the two maps on $0\to1$ and $m+2\to m+3$ are invertible as before. Contract them and renumber the remaining vertices in order. The quiver is now the path $0\to\cdots\to m+1$ with three additional arrows $0\to m+1$. The strict signs are

$$k_1>k_0,\qquad k_m>k_{m+1}.$$

Forget the three additional arrows of a putative exceptional solution $K$. Its path restriction is rigid: projection of the surjective change-of-basis differential onto the retained arrow blocks gives exactly the differential for the restriction. Decompose the restricted representation into intervals by the type A classification. An interval here has one-dimensional spaces on its consecutive vertices, identities between them and zeros elsewhere. The two strict inequalities require an interval starting at $1$ and an interval ending at $m$. If every interval met an end vertex, these would have to be $[1,m+1]$ and $[0,m]$. But in the path Euler form

$$\chi([0,m],[1,m+1])=m-(m+1)=-1,$$

contradicting rigidity. An interval avoiding both ends therefore occurs. It splits off as a summand of the full representation since the forgotten arrows use only the two ends. Indecomposability and the inequalities now force $K=[1,m]$. Conversely this interval has scalar endomorphisms, Euler norm one and both strict signs. Its support has size $m$.

For the assertion about sections, both strict inequalities give nonzero maps $\tau^{-1}Y\to K$ and $K\to\tau X$ by duality in the ambient category. Separation forces $K$ to be regular. This reasoning holds in each section. Source and sink changes transport regulars to regular modules in both directions and preserve the pairings, the two perpendicular conditions and exceptionality. Thus every solution transports back to the unique interval just found. Its filtration by the $m$ ambient simples $S_2,\ldots,S_{m+1}$ stays a filtration in the new perpendicular category. Indeed all the factors and the interval submodules are regular, the latter by extension closure or by the two cones for nonnegative vectors supported in the interior. Their exact sequences transport to triangles of modules, hence to short exact sequences. The $m$ factor classes stay linearly independent in the ambient lattice. Their nonnegative simple coordinates in the new perpendicular category sum to the coordinates of the solution. Its support must therefore have size at least $m$. $\square$

### Endpoints two translates apart

**Corollary.** For Hom-orthogonal compatible regular $X,Y$ with $Y=\tau^2 X$, the unique solution of the two Euler inequalities in $\mathcal H$ is $V=\tau X$. In particular $a=b=1$ and $p_X\le p_Y$ is forced.

**Proof.** For regular modules, Auslander–Reiten duality identifies the duals of $\operatorname{Ext}^1(V,X)$ and $\operatorname{Ext}^1(Y,V)$ with $\operatorname{Hom}(X,Y)$ and $\operatorname{Hom}(X,Y)$, respectively. The spaces $\operatorname{Hom}(V,X)$ and $\operatorname{Hom}(Y,V)$ both identify with the dual of $\operatorname{Ext}^1(X,Y)$ after translation. Thus $V\in\mathcal H$. It is exceptional, and $\chi(X,V)=\chi(V,Y)=-\chi(V,V)=-1$.

For any solution $K$, the exceptional pairs $(X,K),(K,Y)$ with negative forward Euler values give $\operatorname{Hom}(X,K)=\operatorname{Hom}(K,Y)=0$. By duality these vanishings give $\operatorname{Ext}^1(K,V)=\operatorname{Ext}^1(V,K)=0$. But $\chi(K,V)=-\chi(X,K)>0$ and $\chi(V,K)=-\chi(K,Y)>0$. Acyclicity of the endomorphism quiver of the rigid sum again gives $K\cong V$. Apply the two-comparison proposition and link connectedness to force the inequality. $\square$

This case can be recognized from the matrix alone. In the notation of [the transjective test](P11-TRANSJECTIVE.md), for a regular pair $x,y$ check $H_{xy}=H_{yx}=0$ and

$$c^2 U^{-T}e_x=U^{-T}e_y.$$

Indeed $-C U^{-T}e_x$ represents the module $X$ and $Cc=\Phi C$. The equality tests precisely $\tau^2X\cong Y$, since both regular modules are rigid and rigid modules are determined by their dimension vectors. The same bit estimates as for the transjective test give polynomial cost. [Kerner's lemma](../papers/hubery-cluster-complex-0812.1475/main.tex#L210)

## A rank test for simple endpoints

Suppose $X=S_x,Y=S_y$ are nonadjacent regular simples in an acyclic presentation $Q$. Write $a,i$ for the outgoing and incoming multiplicity vectors at $x$ and $b,j$ for the incoming and outgoing vectors at $y$. All four vectors are on the remaining labels. Denote their supports by $A,I,B,J$ respectively.

**Theorem.** Suppose $I\cap B$ and $A\cap J$ are both nonempty. Then a regular variable $M$ with comparisons $X\to M\to Y$ in a common cluster exists if and only if

$$A\setminus J\ne\varnothing\quad\text{or}\quad B\setminus I\ne\varnothing.$$

The necessity holds without either nonemptiness assumption. In this test the input consists of the acyclic presentation and the simple labels. It takes a linear scan of their incidence rows. The witness below has a dimension vector with polynomial bit length.

**Contraction.** In $\mathcal H={}^\perp S_x\cap S_y^\perp$ the combined map from the incoming spaces to the space at $x$ and the combined map from the space at $y$ to the outgoing spaces are isomorphisms. This follows from the same Hom and Euler calculation as for the unit path. Hence $\mathcal H$ is equivalent to representations of the quiver obtained by deleting $x,y$ and adjoining one arrow per two-path through either vertex. In one direction use the composites. In the inverse direction insert the two direct sums, using the new arrows as blocks of the outgoing maps at $x$ and the incoming maps at $y$. The two isomorphisms identify this reconstruction with the original representation, also on morphisms. In particular the quiver stays acyclic. For a dimension vector $k$ in the contracted quiver the two strict signs become

$$a\cdot k>i\cdot k,\qquad b\cdot k>j\cdot k.\tag{1}$$

**Necessity.** For a rigid representation the linear map from changes of basis to infinitesimal changes of the arrow tensors is surjective. In coordinates it sends $(F_v)_v$ to $(F_t K_e-K_e F_s)_{e:s\to t}$. Its cokernel classifies self-extensions by splitting them at each vertex and recording the upper right block of each arrow. Project the target onto arrows internal to any vertex set $D$. These blocks use only the vertex maps on $D$, so the restricted representation is rigid. In particular

$$\sum_{e:s\to t\text{ in }D}k_s k_t\le \sum_{s\in D}k_s^2.$$

Assume $A\subseteq J$ and $B\subseteq I$. Then $A,B$ are disjoint. On $D=B\cup A$ the two families of shortcut arrows contribute

$$ (i_B\cdot k)(a\cdot k)+(b\cdot k)(j_A\cdot k) > (i_B\cdot k)^2+(j_A\cdot k)^2\ge\sum_{s\in D}k_s^2,$$

where subscripts restrict the sum. Indeed (1) gives positive mass on each of $A,B$ and the weights $i_r,j_s$ are at least one for $r\in B,s\in A$. This contradicts surjectivity.

**Sufficiency.** If $A\cap B$ contains a vertex, its simple in the contracted quiver satisfies (1). Assume henceforth $A\cap B=\varnothing$. By duality we may take $u\in A\setminus J$, since reversing all arrows and exchanging $x,y$ interchanges the alternatives and the inequalities. Take $r\in I\cap B$ and $s\in A\cap J$. In the contracted quiver let $d$ and $c$ count the arrows $r\to u$ and $r\to s$, respectively. Write $e$ for the signed number of arrows from $u$ to $s$. We have

$$d\ge i_r a_u,\qquad c\ge i_r a_s+b_r j_s.$$

Take support $\{r,u,s\}$ and dimensions

$$ k_s=1,\quad k_r=m=c+d[e]_+,\quad k_u=d m+[-e]_+.$$

For $e\ge0$, identify the space at $u$ with $d$ copies of the space at $r$, using the $d$ inclusions on $r\to u$. Use the $c$ maps $r\to s$ and the $de$ components of the $e$ maps $u\to s$ as a basis of the dual of the $m$-space. Every endomorphism acts by the scalar at $s$ on the whole representation. For $e<0$, use a dual basis on $r\to s$ and make the space at $u$ the sum of all incoming copies from $r,s$, with their inclusions. Again all endomorphisms are scalar. In both cases

$$m^2+k_u^2+1-cm-dm k_u-|e|k_u=1,$$

so the representation is exceptional. Finally $a_u k_u+a_s>i_r m$ since $a_ud\ge i_r$, and $b_r m>j_s$ since $m\ge c>j_s$. These are exactly (1). The two-comparison proposition finishes the proof. $\square$

**Strict feasibility without rigidity.** For the acyclic arrows $01(1),02(2),13(2),23(1)$ take $x=1,y=2$. The contracted quiver has four arrows $0\to3$. Its signs require $2k_3>k_0$ and $2k_0>k_3$, which hold at $(1,1)$. The theorem excludes every rigid solution. Both endpoints are regular. For instance, with $P=\Phi$ or $\Phi^{-1}$ the columns $v_t=P^te_i$, $i=1,2$, are nonnegative at $t=0,1,2,3$, with $v_3\ge v_2\ge v_0,v_1$ by direct multiplication. The characteristic polynomial $(z^2-7z+1)(z^2+z+1)$ gives $v_{t+4}=6v_{t+3}+5v_{t+2}+6v_{t+1}-v_t$, preserving nonnegativity in both directions.

### A common sign for compatible summands

Continue to assume $A\subseteq J$ and $B\subseteq I$, and let $D=B\cup A$. For any representation $W$ write $k$ for its dimension vector away from $x,y$, and set

$$\delta(W)=\sum_{s\in A} k_s-\sum_{r\in B} k_r.$$

**Lemma.** If $W\oplus X\oplus Y$ is rigid, all indecomposable summands of $W$ meeting $D$ have nonzero defect $\delta$ of the same sign. For an indecomposable summand $N$ distinct from $X,Y$, a nonzero map $N\to X$ forces positive defect, and a nonzero map $Y\to N$ forces negative defect.

**Proof.** The representation on the contracted quiver obtained by taking the composites through $x$ and $y$ is rigid. To prove this, write $L$ for the combined incoming map at $x$ and $R$ for its combined outgoing map, with a separate copy of the space for each incident arrow. The equality $\operatorname{Ext}^1(W,S_x)=0$ gives injectivity of $L$ by the Hom and Euler calculation. Choose a left inverse $L^-$. A prescribed infinitesimal change $U$ of the shortcut arrows is one rectangular array of blocks between these direct sums. Vary $R$ by $UL^-$ and leave $L$ fixed. This produces the required change $U$ of $RL$. Do the same at $y$ using $\operatorname{Ext}^1(W,S_y)=0$. These variations and those on the retained arrows can be specified independently by nonadjacency of $x,y$.

Rigidity supplies vertex maps $F_v$ realizing those variations. With $F_{\rm in},F_{\rm out}$ their direct sums over the incoming and outgoing arrows at $x$, we get

$$U=(F_{\rm out}R-RF_x)L+R(F_xL-LF_{\rm in})=F_{\rm out}RL-RLF_{\rm in}.$$

Thus the retained vertex maps realize every variation downstairs, proving surjectivity. Restrict further to $D$ as in the rank test.

Write $s=\sum_A k_v$ and $r=\sum_B k_v$. If the restriction is nonzero, the scalar identity lies in the kernel of the change-of-basis differential. Hence the dimension inequality is strict. Every pair in $B\times A$ gives at least two shortcut arrows, so

$$s^2+r^2\ \ge\sum_{v\in D} k_v^2\ >\ (i_B\cdot k)(a\cdot k)+(b\cdot k)(j_A\cdot k)\ \ge\ 2rs.$$

This excludes $s=r$. Two summands of opposite nonzero defects could be taken with positive integral multiplicities giving defect zero. The resulting sum would still be rigid together with $X,Y$ and would meet $D$, a contradiction.

Apply this argument with $W=N$. If $N\to X$ is nonzero then $\operatorname{Hom}(X,N)=0$ by acyclicity of the endomorphism quiver. The combined outgoing map at $x$ has kernel $\operatorname{Hom}(S_x,N)$ and cokernel $\operatorname{Ext}^1(S_x,N)$ by the simple's projective resolution. Both vanish, so the map is an isomorphism. Thus $a\cdot k=\dim N_x$, and $\dim N_x-i\cdot k=\chi(N,S_x)=\dim\operatorname{Hom}(N,S_x)>0$. In particular $s>0$. Were $r\ge s$, the two terms in the middle of the last display would sum to at least $r^2+rs\ge r^2+s^2$, a contradiction. The assertion for $Y\to N$ follows by duality. $\square$

Consequently a single cluster containing $X,Y$ admits no Hom comparison path from $X$ to $Y$ of any length. In a simple path the first interior variable has positive defect and the last negative, contradicting the lemma for the sum of the regular modules in the cluster.

**Across clusters.** Suppose also that $D$ covers every other vertex of the acyclic presentation. Then no word retaining both $X,Y$ forces $p_X\le p_Y$ by legality of its requested moves. Indeed every other regular variable in a cluster containing $X,Y$ meets $D$, since a module supported on $x,y$ splits as a sum of these two simples. Each pair of consecutive interior vertices on a Hom path has the same defect sign by the lemma applied in its witnessing cluster. Thus the path cannot connect the two required signs. Apply the first-rule occurrence graph with $X$ high and $Y$ low. This argument also works with endpoint properness required at every direction outside the pair. Each terminal comparison through such a direction is realized in the current cluster or after a single additional exchange retaining the pair, as in the fixed-variable lemma.
