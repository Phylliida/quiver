# The transjective comparisons in wild type

Let $B$ be connected, skew-symmetric and mutation equivalent to a wild acyclic quiver. Use the preprojective reference $g$ of [Binary heights](P11-HEIGHTS.md), corresponding to the kernel at $t=\rho^{-1}$, where $\rho>1$ is the dominant Coxeter root. Write $U$ for its companion in vertex labels, $H=U^{-1}$ and $c=-U^{-1}U^T$. We give a polynomial test determining every forced comparison involving a transjective label, and a converse for orders with constant regular height. [Exact implementation](checks/p11_transjective.py)

## The test

First check the prescribed windings. Use potentials

$$d(i\to j)=g(i\to j)+p_j-p_i,\qquad \min_i p_i=0.$$

The following definition of the transjective set $T$ uses only the matrix and its prescribed cyclic class. Take **any** order in that class and its companion $V$. Choose real nonzero vectors $z_+,z_-$ in the right kernels of $V+\rho V^T$, $V+\rho^{-1} V^T$, respectively. Normalize the relative sign by

$$ (z_++z_-)^T V(z_++z_-)>0.$$

Set $T=\{i:z_+(i)z_-(i)<0\}$ and $R=\{1,\ldots,n\}\setminus T$. Flipping comparisons between the two signs of $z_-$ gives the reference $g$ by the Perron rule.

**Theorem.** Every TLP order satisfies

1. $p_i\in\{0,1\}$ for all $i$.
2. $p_r\le p_x$ for $r\in R$ and $x\in T$.
3. For $x,y\in T$,
   $$p_x\le p_y\quad\text{if}\quad(c^s U^{-T})_{yx}>0\quad\text{for some }0\le s<n.$$

Conversely, if $p$ is constant on $R$ (including $R$ empty), conditions 1–3 suffice for TLP. Moreover the inequalities in 2 and 3, together with reflexivity, give exactly the forced weak comparisons involving at least one label of $T$. Each comparison outside that relation involving $T$ can be violated by a seed order.

Thus the TLP question on $B$ is decided by this test whenever $|R|\le1$. In general a vector satisfying 1–3 and taking both values on $R$ has value one everywhere on $T$.

## Sections and the two reference orders

We spell out the conventions because they determine the direction of the inequalities. Work with a hereditary realization with Euler matrix $E$ and derived category $\mathcal D$. Let $\tau$ be Auslander–Reiten translation and $\Phi=-E^{-1}E^T$ its action on classes. The cluster category is the orbit by $\tau^{-1}[1]$. Represent the summands of the given cluster by vertices in the transjective component $\mathcal T=\mathbb Z Q^{\rm op}$ of $\mathcal D$ or by regular modules. Write $X$ for the object of label $x$. In $\mathcal T$ every arrow is a translate of $P_j\to P_i$ or $P_i\to\tau^{-1}P_j$ for some arrow $i\to j$ of $Q$. Nonzero morphisms in $\mathcal T$ imply directed paths. We use the hereditary facts and slice hearts in the [acyclicity manuscript](../../writeup/acyclicity.tex#L258), with the [section convention](../../writeup/acyclicity.tex#L661) and [Lemma D](../../writeup/acyclicity.tex#L1350).

A section $\Sigma$ gives a hereditary category with projectives the $P_i$ of that section. Write $\mathcal T_{\ge\Sigma}$ for the union of the tails $\{\tau^{-r}P_i:r\ge0\}$ and $\mathcal T_{<\Sigma}$ for its complement. The former set is closed under successors. Conversely any successor-closed set meeting each orbit in a nonempty proper tail has a section as its set of first vertices. Indeed the two arrows between neighboring orbits force their first vertices to be adjacent. The seed order $g_\Sigma$ uses the acyclic root with initial cluster $\Sigma[1]$. Its fundamental-domain representatives are the regular modules, the preprojectives in $\mathcal T_{\ge\Sigma}$, and $(\tau^{-1}X)[1]$ for $X\in\mathcal T_{<\Sigma}$. This last formula includes the shifted projectives.

For any cluster, with the transjective representatives fixed, define $q_\Sigma(x)=[X\in\mathcal T_{<\Sigma}]$. Then

$$g_\Sigma(i\to j)=g(i\to j)+q_\Sigma(j)-q_\Sigma(i). \tag{1}$$

To verify this, start sufficiently far back with all transjective representatives preprojective. By the selection theorem the seed order there is $g$. Moving a section forward replaces a source $P_k$ of the section by $\tau^{-1}P_k$. Equivalently $k$ is a sink of the current hereditary quiver. By the [sink rerooting calculation](P10-PROOF.md#placing-a-sink-last), the order stays fixed up to wiggles unless a column $c_x=-e_k$ occurs. In that case $x$ moves from last to first and its height increases by one. The exception occurs exactly at $X=P_k$. In fact $c_x=-e_k$ implies that the right Euler-dual column is $D_x=-e_k$, since all other columns have $k$-coordinate zero and row $k$ of $E$ is the unit row. Conversely $D_x=-e_k$ forces $c_x(k)=-1$, so $c_x$ is negative. Back substitution on the negative block gives $D_x\le c_x\le0$ componentwise and thus $c_x=-e_k$. By Lemma D, $-D_x=e_k$ identifies the simple projective $P_k$. Exactly that vertex crosses the section at the step. This proves (1) by successive moves. The moves suffice since any two sections are related by source and sink changes, using the inverse identity for a backward step.

The seed order with the section sufficiently far forward is the other Perron order, and its height relative to $g$ is $[x\in T]$. Here is the justification that the sign test defining $T$ recognizes the corresponding objects. In a preprojective placement write $C$ for the c-matrix, $D=C U^{-T}$ for the Euler dual and $y^\pm>0$ for the $\rho^{\pm1}$ eigenvectors of $\Phi$. We have $\chi(y^-,y^+)>0$ and $\chi(y^+,y^-)=-\rho\chi(y^-,y^+)$. Both self-pairings vanish by invariance. Thus a pair of kernel vectors with the required relative sign is $C^{-1}y^-$ and $-C^{-1}y^+$. The $x$-coordinates of $C^{-1}y^-$ and $C^{-1}y^+$ are $\chi(D_x,y^-)$ and $\chi(D_x,y^+)$. Up to positive factors these are the two Perron functionals $-\chi(y^-,-)$ and $-\chi(y^+,-)$ at $D_x$, by the Coxeter identity. Their signs agree on preprojective classes and differ on regular classes. Here $D_x$ is minus the corresponding module class. Including the minus in the normalized pair therefore gives negative product exactly for transjective labels. A source-to-sink flip of a linear class multiplies the affected coordinates by $-\rho$ and $-\rho^{-1}$, preserving the product sign, with the relative normalization preserved by congruence. This proves the description for the starting $V$. [Perron functionals](../../writeup/acyclicity.tex#L273) · [Flip rule](../../writeup/acyclicity.tex#L1323)

Applying the binary-height theorem to $g$ and to the order in (1) with $q_\Sigma=[x\in T]$ gives spread at most one for $p$ and $p-[x\in T]$. This proves 1 and 2.

## Reading the transjective paths

For transjective labels $x,y$ we claim

$$Y\rightsquigarrow X\quad\Longleftrightarrow\quad (c^s U^{-T})_{yx}>0\text{ for some }0\le s<n. \tag{2}$$

Indeed $C^{-1}\Phi C=c$ and $D^T E C=I$, so the entry equals $\chi(Y,\tau^s X)$ in a preprojective placement. For any fixed $s$ we may use a section far enough back that both objects are modules. Positivity implies a nonzero morphism and hence a path $Y\rightsquigarrow\tau^s X$. Continue along the meshes to $X$.

Conversely let $\Gamma$ be the first vertices in the successor set of $Y$, including $Y$ itself. Connectedness and the two types of arrows in $\mathbb Z Q^{\rm op}$ imply that the set meets each orbit in a nonempty proper tail. Thus $\Gamma$ is a section. Its only source is $Y$, since a path from $Y$ to another first vertex ends with an arrow from another first vertex. Indeed, if the last predecessor were later on its orbit, translating the last arrow by $\tau$ would contradict firstness. Use $\Sigma=\tau^{-1}\Gamma$ as section. Then $Y=\tau P_i$ for the unique sink $i$ of its hereditary quiver. Every $j$ admits a directed path $j\rightsquigarrow i$ there. Write $X=\tau^{1-m}P_j$ with $m\ge0$. At $s=m$ we have $\chi(Y,\tau^s X)=\chi(P_i,P_j)>0$. For $0\le s<m$, $\tau^s X$ is a module and $Y=I_i[-1]$ with $I_i$ injective, so the Euler value is the dimension of an $\operatorname{Ext}^1$ space and is nonnegative. If $m\ge n$ and the first $n$ terms all vanish, Cayley–Hamilton makes the whole sequence vanish. This proves (2).

## Forcing the path inequalities

Fix distinct $x,y$ with $Y\rightsquigarrow X$. Use the section $\Sigma$ and the vertex $i$ of the preceding proof. In any cluster along a word we can propagate the preprojective reference by using a common sufficiently early section as root. The finitely many transjective representatives occurring along the word are then all preprojective. This gives exactly the reference $g$ at each stage. Indeed two such early sections give the same frame pairings by Lemma D, since the classes of the fundamental-domain lifts agree in $\mathcal D$ and determine the dual basis. Consequently the height difference on any two untouched labels remains fixed along every lift relative to these references.

If $X=\tau P_j$ then $H_{xy}=\chi(Y,X)>0$. At any cluster a nonzero $(U^{-1})_{xy}$ implies a path of comparisons from $x$ to $y$ in the reference order by the finite geometric expansion of the inverse. On an edge directed from $a$ to $b$ by that order, $p_a\le p_b$ follows from the degree bounds, whichever way the quiver arrow points. Thus this path already forces the inequality, even for a lift without a linearly proper endpoint.

In the other case $X$ is a module with support $S$ avoiding $i$, since $Y$ represents $P_i[1]$ and compatibility gives $\operatorname{Hom}(P_i,X)=0$. We use the support-tilting description of clusters. A rigid module on $S$ extends to a tilting module on $S$. Adding the $P_l[1]$ for $l$ outside $S$ gives a cluster of the full quiver containing $X,Y$. Within this family use the negative completion away from $x$ on $S$ from [Binary heights](P11-HEIGHTS.md#completing-away-from-two-labels). All other columns on $S$ are then negative. This works in the full quiver because mutation from the section seed in letters of $S$ keeps the coefficient columns on $S$ supported there and restricts to principal-coefficient mutation for the induced quiver. Every outside label keeps its initial variable. The variables on $S$ are modules since $X$ is sincere there and rules out every shifted projective on $S$. The resulting cluster can be reached from our starting one with $x,y$ fixed by connectedness of the link. [Hubery, support tilting](https://arxiv.org/abs/0812.1475) · [Cao–Li, connectedness](https://arxiv.org/abs/1803.05281)

Choose a path in the hereditary quiver from a vertex of $S$ to $i$, and an arrow $a\to j$ where it leaves $S$. Let $Z=\tau P_j$ of label $z$, allowing $z=y$. In the preprojective reference of the resulting cluster $H_{zy}=\chi(P_i,P_j)>0$. Hence $p_z\le p_y$ by the path-of-comparisons argument. We now work relative to the section order $g_\Sigma$ at this cluster. By (1) its heights satisfy

$$p^*_x-p^*_z=p_x-p_z+1. \tag{3}$$

Write $O$ for the outside labels, identified with their projective indices, and $M_s$ for the modules at the other labels, indexed by $s\in S$ after relabeling. Use $E$ for the hereditary Euler matrix in this section. Put $U_*=C_*^TEC_*$ and $H_*=U_*^{-1}$ for this seed. In the order $O,S$ the right dual columns are $[P_l]$ on $O$ and $-[M_s]$ on $S$. Thus

$$ (H_*)_{SO}=0,\qquad (H_*)_{OO}=((E^{-1})_{OO}),\qquad (H_*)_{ls}=-\chi(M_s,P_l)\quad(l\in O,s\in S). $$

The label $j$ can and will be chosen **maximal in the reachability order among outside vertices receiving an arrow from $S$**, so no successor of $j$ belongs to $S$. Indeed every vertex of $S$ reaches $i$ outside $S$, so a return to $S$ would yield a later exit. In particular no path from $j$ to an outside vertex passes through $S$. Thus the $j$-row of $((E^{-1})_{OO})^{-1}$ is the $j$-row of $E_{OO}$, by the projective path recursion. Put $W=B_{OS}$ at this cluster. Since $U_*$ is block upper triangular its upper right block is $-W$. Block inversion gives

$$ (W (H_*)_{SS})_{js}= -\chi(M_s,P_j)+\sum_{j\to l} b^\Sigma_{jl}\chi(M_s,P_l)=-\chi(M_s,S_j)=\sum_{t\to j} b^\Sigma_{tj} (M_s)_t. \tag{4}$$

Here $b^\Sigma$ denotes the hereditary quiver, the sums use each distinct neighbor once, and $S_j$ is the simple at $j$. This row is nonnegative and strictly positive at $s=x$, since $X$ has positive dimension at $a$. Also all outside variables can precede the modules in the seed order, by block triangularity.

If $c_x$ is positive, put it first within $S$. Its column in $(H_*)_{SS}$ is the unit column there. So (4) gives an arrow $z\to x$ of reference degree zero. If $c_x$ is negative, every column in $S$ is negative. This block is acyclic and the source sweep of [Binary heights](P11-HEIGHTS.md#a-source-sweep) applies to the $j$-row of $W$ by (4). Stop just before $x$. Again there is an arrow $z\to x$ of formal degree zero. The sweep uses only the row at $z$ and the block on $S$.

In either case a lift must satisfy $p^*_x-p^*_z\le1$, because $x,z$ remain untouched throughout the sweep. Equation (3) gives $p_x\le p_z\le p_y$. These tests use one completion word and one sweep fixed in advance. They work for every choice of signs realizing that word. This proves 3.

## Realizing the transjective heights

Suppose 1–3 hold with $p$ constant on $R$. If $R$ is nonempty its common value is zero by normalization and 2. Among the finitely many transjective labels, the set with $p=0$ is closed under taking successors in that finite set by (2) and 3. In the full component take all successors of its members, including the members themselves, and adjoin the tails of a section far enough forward to omit all the specified labels. This gives nonempty proper tails on all orbits, closed under successors. The section determined by their first vertices has $q_\Sigma=p$ on the cluster. Equation (1) realizes the proposed class as a seed order, proving TLP.

For any two transjective labels with $Y$ failing to reach $X$, take the successors of $Y$ as the zero set and assign one to the other transjective labels. This realizes $p_X>p_Y$. Taking all transjective heights one and all regular heights zero realizes strictness in every mixed comparison. This establishes the asserted exactness.

## Computation

The exact sign calculations use the polynomial-time part of SELECT with the wild mutation-acyclicity promise. Compute the signs on any representative of the prescribed cycle class, reverse precisely the comparisons between opposite signs of $z_-$, and take a linear extension to compute $U$. Use (2) in this order, translating the labels back. The matrices are integral. With $\beta=2+\max|b_{ij}|$, the finite expansion of $U^{-1}$ gives $O(n\log(n\beta))$ bits per entry, and $n$ multiplications by $c$ take polynomial bit time. [Spectral computation](../../writeup/acyclicity.tex#L1499)

`comparisons(B, order)` returns the fields `reference`, `heights`, `transjective`, `regular`, `forced`, `verdict`, `reason` on zero-based labels. The listed pairs give $p_x\le p_y$. It includes the reference edges and the immediate linear-properness comparisons too. The possible verdicts are `False` for failure of a necessary condition, `True` for a section realization, and `None` for surviving orders with unequal regular heights. [Implementation](checks/p11_transjective.py)
