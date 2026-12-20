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
