# Binary heights for totally linearly proper orders of wild type

We use the degree and height conventions of [P11](P11-TLP-GENERAL.md). All vertices keep their original labels when we change the order of rows and columns. A positive column means a nonzero entrywise nonnegative column. A **strictly** positive column has every entry positive.

## Statement

Let $B$ be connected and mutation equivalent to a wild acyclic quiver. Let $g$ be either one of the two orders selected by the Perron rule (the all-one-sign right kernel of $U+tU^T$ at $t=\rho$ or $t=\rho^{-1}$, with $\rho>1$ the dominant Coxeter root). Here $U$ is the unitriangular companion with $U_{ij}=-b_{ij}$ for $i$ before $j$. We also write $g$ for the degrees of its arrows.

**Theorem.** For every TLP order with degrees $d$, the potentials in

$$d(i\to j)=g(i\to j)+p_j-p_i$$

can be translated to lie in $\{0,1\}$. In fact for each pair $x,y$ a single word avoiding both suffices to force $|p_y-p_x|\le1$. If $(U^{-1})_{xy}>0$ for distinct labels, one can force $0\le p_y-p_x\le 1$.

This applies separately to both choices of $g$. In particular each gives a polynomial-time necessary test. Compute the signed potentials of a proposed order by integration after checking the windings. The two reference orders can be found directly from that order using the sign rule for the kernels above, by the selection theorem and the bit complexity of SELECT. [Selection and Perron flips](../../writeup/acyclicity.tex#L1318)

## The seed used as reference

Take an initial acyclic quiver over an algebraically closed field with Euler matrix $E$. Use the convention $E_{ij}=\delta_{ij}-[b^0_{ij}]_+$. For a seed let $C$ be the c-matrix, and put

$$U=C^TEC,\qquad H=U^{-1},\qquad D=E^{-T}C^{-T}=C H^T,\qquad F=E^{-1}C^{-T}=C H.$$

Thus $D^TEC=I=C^TEF$, $D^TED=H^T$ and $F=-\Phi D$ for $\Phi=-E^{-1}E^T$. The noncrossing order places positive columns before negative columns, makes $U$ upper unitriangular and has $B=U^T-U$. On either sign separately the strict upper triangle of $U$ is nonpositive. The seed order propagates under the c-sign moves, as in [the proof for acyclic quivers](P10-PROOF.md#acyclic-quivers-stars-and-the-count-l1). A step at $k$ leaves every column of $D$ and $F$ other than $k$ unchanged, by the inverse transpose of the signed column update of $C$. Consequently it preserves $H_{ij}$ for $i,j\ne k$.

We will first prove the pair assertion at any seed with

$$ D<0,\qquad F>0 \tag{1}$$

entrywise strictly. We recall why both Perron orders admit such a realization. In the selection theorem's proof, rerooting the acyclic seed at sufficiently distant repetitions of the sink round, respectively the source round, gives each of these two orders. In the original topological numbering their dual columns, after the finite initial segment, are $\Phi^m d_i$, respectively $\Phi^{-m}d_i$, for fixed real roots $d_i$. This is the stabilization of the c-frame in the shifted simple basis, applied to the Euler dual by the isometry $\Phi$. Equivalently one can use the source and sink round formulas for the dual columns. [Selection theorem and shift proof](../../writeup/acyclicity.tex#L1398) · [Dual column formulas](../axiom-removal/BLUEPRINT.md#32-f2-re-rooting-by-a-source-round-left-end-formula-port-of-prefixroot)

Dividing by $\rho^m$ gives a nonzero multiple of a strictly positive eigenvector for each column by the Perron functionals lemma, including its nonvanishing assertion on real roots. The only possible positive dual columns are the finitely many initial projective classes. Thus each limit is strictly negative. The same conclusion holds after applying $\Phi$ since its eigenvalue on each limiting line is positive. This proves (1). [Perron functionals](../../writeup/acyclicity.tex#L273) · [Dual signs](../axiom-removal/BLUEPRINT.md#31-f1-lemma-d-sign-form-new)

We use the standard acyclic seed correspondence in the following form. When all right dual columns are negative, $-D_j$ are the dimension vectors of the summands $T_j$ of a tilting module $T$ for the initial path algebra. Indeed Lemma D identifies $D_j$ with the negative class of the corresponding summand in the fundamental domain of modules and shifted projectives. Negativity places each summand in the module category. Cluster rigidity gives module rigidity, and the $n$ distinct summands give a tilting module by the hereditary tilting theorem. In particular

$$H_{ij}=\chi(T_j,T_i)=\dim\operatorname{Hom}(T_j,T_i)\ge0.\tag{2}$$

See [Lemma D with the conventions used here](../../writeup/acyclicity.tex#L1350) and [Hubery, section on tilting modules](https://arxiv.org/abs/0812.1475).

## Completing away from two labels

Fix $x,y$. We can reach a seed with all columns outside $\{x,y\}$ negative using only the other letters. To check the sign in this assertion, perform a sink round at the initial acyclic quiver, in reverse topological order. This gives the initial matrix with coefficient block $-I$. From there negating the entire extended matrix identifies the pattern with principal coefficients at the opposite quiver. In that pattern take the Bongartz completion of the two variables of interest, with every other column positive. Such a completion exists by Cao–Gyoda–Yurikusa, Definition 4.8 and Theorem 4.14. The seeds containing those variables are connected by the other mutations by Cao–Li. Here the seed of interest in the opposite pattern is obtained by walking back along the sink round and then following the original word. Transport the connecting path back by negation. This proves the assertion without changing the specified variables. [Bongartz completion via c-vectors](https://arxiv.org/abs/2106.11668) · [Cao–Li, connectedness of seeds containing specified variables](https://arxiv.org/abs/1803.05281)

Continue to use $C,U,H,D,F$ for the matrices at this completion. In particular $D_x,D_y$ are still strictly negative and $F_x,F_y$ strictly positive. For any negative column $c_j$, the formula $D_j=\sum_i H_{ji}c_i$ only uses negative columns, with nonnegative coefficients and diagonal coefficient one. Indeed the negative diagonal block of $U$ has the form $I-L$ for a strictly upper triangular $L\ge0$. Thus (2) applies at this completion as well.

We follow the c-signs for the reference along the completion word. Any lift of the tested class has the **same original difference** $p_y-p_x$ relative to this reference. Indeed each move changes only the height at the requested index, adding the actual sign bit minus the reference sign bit. We may also propagate by a formal bit regardless of legality by the same degree formulas, as in P11 §3.3.

## A source sweep

Suppose the positive columns are the first block and let $N$ denote the negative block. In the case when the positive labels are pairwise nonadjacent we have

$$U=\begin{pmatrix} I&-W\\0&I-L\end{pmatrix},\qquad
H=\begin{pmatrix}I&V\\0&(I-L)^{-1}\end{pmatrix},\qquad V=W(I-L)^{-1}.$$

The entries $W_{xi}=b_{xi}$ are signed and $L$ is the upper triangular matrix of arrow multiplicities on $N$. Mutate $N$ in topological order, using formal plus at each step. Immediately before $i$ is requested, the entry from a positive label $x$ to $i$ is $V_{xi}$. In fact, $i$ is a source on $N$ at its turn. With $r_i$ denoting the entry in question, mutation gives

$$r_i=W_{xi}+\sum_{j<i}[r_j]_+L_{ji}.$$

By (2), $V\ge0$, and $V=W+VL$. Induction gives the formula. The formal degrees within $N$ stay zero. Every positive entry from $x$ to a label still awaiting its turn has degree zero. This holds initially by the order and then by addition of shortcut degrees through each source. For the same reason a negative entry into an unvisited column can persist or be canceled or overcome by these shortcuts. Upon being overcome the positive arrow has degree zero.

## Forcing the comparison

If the two labels are adjacent at the completion, their edge gives the unit bound. More precisely, the nonzero entry of $H$ on the pair, if any, points in the order direction by triangularity. On a pair ordered $x$ before $y$ either arrow then gives $0\le p_y-p_x\le1$. Assume henceforth the pair nonadjacent there.

At least one of the pair has positive c-column, since otherwise $C H$ would be nonpositive. If only $x$ has positive column, $F_y>0$ forces $H_{xy}>0$ by (2). Run the source sweep **only up to, and excluding, $y$**. It gives the arrow $x\to y$ of weight $H_{xy}$ and formal degree zero. Thus $0\le p_y-p_x\le1$. Interchanging the two labels handles the other one-positive case.

Suppose both have positive columns. Then $H_{xy}=H_{yx}=0$ and $c_x=F_x$, $c_y=F_y$ are strictly positive. We prove that some $j\in N$ satisfies

$$V_{xj}>0,\qquad V_{yj}>0.\tag{3}$$

Take an indecomposable projective $P_i$ of the initial algebra. As $T$ is tilting there is a coresolution

$$0\longrightarrow P_i\longrightarrow T^0\xrightarrow{f} T^1\longrightarrow0,\qquad T^0,T^1\in\operatorname{add} T.$$

Cancel all isomorphism summands of $f$. The two terms now have disjoint indecomposable supports. To see this, every map $u:T^0\to T^1$ is $f a+b f$. Lift $u|_{P_i}$ through $f$ by projectivity, extend the lift to $a:T^0\to T^0$ using $\operatorname{Ext}^1(T^1,T^0)=0$, and factor $u-f a$ through the cokernel of the inclusion of $P_i$. Since $f$ is radical, every $u$ is radical, proving disjointness.

The identity $D C^T=E^{-T}$ expresses the class of $P_i$ as $-\sum_j C_{ij}[T_j]$. The summand classes form a basis, so disjointness shows that $T^1$ consists precisely of $C_{ix}$ copies of $T_x$ and $C_{iy}$ copies of $T_y$, both multiplicities positive, and $T^0$ is supported on $N$. If (3) failed, by (2) every summand of $T^0$ could map into at most one of the two groups in $T^1$. Thus the surjection splits into two surjections with disjoint source groups, putting any zero summands into either group. Neither kernel can be zero, since then the nonzero target would be isomorphic to a summand of $T^0$. This contradicts indecomposability of $P_i=\ker f$. This proves (3).

Stop the sweep just before this $j$. Both arrows $x\to j$ and $y\to j$ now have formal degree zero. Their actual degrees are $p_j-p_x$ and $p_j-p_y$, each zero or one. Subtraction gives the required comparison independently of the new value of $p_j$.

All the words used for a pair avoid its two labels. Existence of any proper lift of the word suffices. For a TLP input such a lift exists even with endpoint linear properness required. The bounds for all pairs prove the theorem. $\square$
