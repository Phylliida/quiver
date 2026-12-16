# A rank-independent lower bound on the Coxeter-plane projection

Supplement to [PROJECTION.md](PROJECTION.md). See also [the typeset proof, Appendix A](projected.pdf). **Working proof.** This is a second way to prove the needed separation; the shorter, rank-dependent proof in the main note does not rely on this one.

Put $r=\rho$, $p=1+r$, $t=1-1/r$, $e=(r-1)/p$, and use the cofactor normalization

$$\kappa(v)=f'(r)R(v)=A(v)F(v)/q.$$

**Claim.** In a connected indefinite acyclic system, every real root satisfies one of the two inequalities

$$\boxed{\quad t\le-\kappa(v)\le p^{n-1}\quad\text{or}\quad
\kappa(v)\ge \frac{(r-1)^5}{16r^7}.\quad}$$

The positive bound also applies to the nonzero difference of two independent real roots paired by two. In particular neither lower bound uses $n$, the largest arrow weight, the size of a candidate frame or the height of a polynomial. We still use $n$ in the upper bound. This result concerns $\kappa$, **not** the unscaled spectral projection $R$.

This gives the `--uniform` alternative in [projected.py](projected.py). Use the same one-period crossing rule. In §5 of the main note replace $B$ by $q$ and $L$ by $(r-1)^5/(16r^7)<t$. Nothing else in the time proof changes.

## 1. A lower bound for principal minors

In hidden coordinates write $M=E+rE^T$, $J=\operatorname{adj} M$, and $c=f'(r)/g$. By §2 of the main note,

$$J_{ij}=c\eta_i\xi_j,\qquad \kappa(v)=c(av)(-bv).$$

For adjacent vertices, give an individual edge weight $w_{ij}=1$ for traversal from $i$ to $j$ along an arrow and $r$ for traversal against one. Thus $M_{ij}$ off the diagonal is minus the sum of these weights. Always $w_{ij}w_{ji}=r$ on one edge. All proper principal minors are positive: this follows from the substochastic matrix argument in the main note.

**Deletion lemma.** Delete a nonempty set of vertices $S$, of which only $b$ touch the complement. Then

$$\det M_{\bar S,\bar S}\ge t^b.$$

Take a forest on the complement leading to $S$, each outside vertex having one parent closer to $S$, and eliminate children before parents by Schur complements. Do the operations in the full matrix but do not eliminate any member of $S$. Every pivot is positive. Every surviving diagonal is nonnegative (a ratio of principal minors), and each negative off-diagonal entry can only become more negative. If a child has pivot $x$, eliminating it lowers its parent's diagonal by at least $r/x$.

A pivot $x<1$ forces its parent's pivot, or final diagonal at $S$, to be less than $p-r=1$. No parent can have two such children, since $2r>p$. Thus all subunit pivots lie in at most $b$ disjoint chains ending at the deleted vertices. Enumerate one chain outwards from $S$. With $x_0=0$ as a lower bound for the parent's final diagonal in $S$, we have $x_j\ge r/(p-x_{j-1})$ (use the actual parent pivot at positive distances). Hence

$$x_j\ge\frac{r(r^j-1)}{r^{j+1}-1},\qquad
\prod_{j=1}^m x_j\ge \frac{r^m(r-1)}{r^{m+1}-1}>t.$$

All remaining pivots are at least one, proving the lemma. In particular $J_{ii}\ge t$, proving the spacelike lower bound. The spacelike upper bound is unchanged.

**Path lemma.** Let $P$ run from $k$ to $l$ along distinct vertices, allowing a return to its starting point only at the end. Suppose every internal vertex has weighted degree two, counting parallel arrows separately; in the closed case the last edge differs from the first. Write $w(P)$ for the product of traversal weights. Then

$$J_{kl}\ge t^2 w(P). \tag{1}$$

For distinct endpoints the adjugate expansion is the sum over simple paths from $k$ to $l$ of their weights times the principal determinant on the unused vertices. To see this, expand the minor by permutations: the chain beginning at $k$ and ending at $l$ has its off-diagonal minus signs cancelled by the cofactor and permutation signs; the remaining permutations sum to the principal minor. Equivalently expand the determinant in a new formal summand at position $(l,k)$ and read its linear coefficient. All terms after grouping by path are positive. Only the endpoints of our path can touch unused vertices. Apply the deletion lemma to its term. A length-zero path uses $J_{kk}\ge t$.

For a closed path of positive length $m$, deleting $k$ isolates the $m-1$ internal vertices as a chain. Its determinant is $1+r+\cdots+r^{m-1}$ by the tridiagonal recurrence. The unused principal determinant is at least $t$ by the deletion lemma (only $k$ can touch it). The path cannot go against the arrows on every edge, by acyclicity, so $w(P)\le r^{m-1}$. This proves (1) also in this case, including the cycle made of two parallel edges.

## 2. Timelike simple roots

We strengthen §3 of the main note without estimating the lengths of any paths. Consider $a_i>0$. There is a path from a vertex $k$ back to $i$, with all internal vertices of degree two, such that

$$a_i\ge \frac{e}{r}\frac{\eta_k}{w(k\rightsquigarrow i)}.\tag{2}$$

For at least two outgoing edges take $k=i$ and an empty path, by $ra_i=\sum_{i\to j}\eta_j-\eta_i\ge e\eta_i$. For one outgoing edge follow it, then follow the unique continuation through vertices of degree two to the first vertex of other degree. This is $k$. As in the main note let $u_j$ be the value of $\eta$ at distance $j$ multiplied by the traversal weights going outwards from $i$. Then $u_1-u_0=ra_i$, successive differences grow by $r$, and at the end, distance $d$, the remaining sum $u_{d+1}$ satisfies $u_{d+1}-u_d\ge e u_d$. For convenience: the last inequality holds because the positive difference rules out a leaf, and each of the at least two remaining edges contributes at least $r u_d/p$ by the eigenvector equation at the other endpoint. Thus $r^{d+1}a_i\ge e u_d$. The product of the outward and return weights is $r^d$, yielding (2).

For $-b_i>0$ apply (2) to the opposite quiver, whose row $a$ is $-b/r$ and whose weights are reversed. This gives a path from $i$ to $l$ with

$$-b_i\ge e\frac{\xi_l}{w(i\rightsquigarrow l)}.$$

In §4 we apply these inequalities to timelike simples in an orientation where $a_i-u b_i\ge0$ for some $u>0$. Since $a_i$ and $-b_i$ have the same nonzero sign, both are positive here.

Concatenate the two paths from $k$ through $i$ to $l$. If both pieces are nonempty, $i$ has exactly one incoming and one outgoing edge, so its degree is two and the pieces begin in different directions away from $i$. An internal vertex of degree two admits only one continuation. Hence the pieces form a path as in (1): an internal repetition would give an entire component of degree two, excluded by indefiniteness. The first and last vertices may coincide. Combining (1) and (2) gives

$$\kappa(e_i)\ge C:=e^2t^2/r.\tag{3}$$

## 3. A short interval of wall levels

Use any simple acyclic orientation. Write $\theta_i=\eta_i/\xi_i$ as in v6.1 and set $d=(r-1)^2/r^3$. The next point is that a very short interval in $\log\theta$ cannot contain a branching directed path.

**Short edge.** If $i\to j$ and $Q=\theta_j/\theta_i<1/(1-d)$, this edge is single, and its two endpoints both have weighted degree two. At one vertex there cannot be two outgoing short edges or two incoming short edges.

Indeed put $x=\xi_j/\xi_i$, $y=\eta_j/\eta_i=Qx$. Use the two-way flows of the arrow inequality in §4 of v6.1. The sum in each direction at $i$ is $G_i=p\eta_i\xi_i$. Across this individual arrow the outgoing amount $F=r\eta_i\xi_j$ has opposite amount $QF/r$. On each other edge the incoming amount is at most $r$ times the outgoing one. Therefore

$$G_i-QF/r\le r(G_i-F),\qquad x\le \frac{r^2-1}{r^2-Q}.$$

Reverse the roles of the flows at $j$ for the same bound on $1/y$. Since $1-1/Q<d$ and $1<Q<r$, both $z=x$ and $z=1/y$ obey

$$1-e/r<\frac{r^2-Q}{Q(r^2-1)}\le z\le\frac{r^2-1}{r^2-Q}<\frac{p}{r}.$$

Thus the residual in the $\xi$ equation at $i$ after the chosen edge, in units of $\xi_i$, satisfies

$$0<p-rx<1+e=2r/p.$$

Every further incident edge contributes at least $r/p$. Hence there is exactly one further edge. Two outgoing short edges are impossible since each contributes more than $r-e>p/2$. In particular the chosen arrow has no parallel copy. Use $1/y$ at $j$ in the $\eta$ equation for the other endpoint.

**Short path.** Suppose $i\to\cdots\to j$ is a nonempty directed path with $\theta_j/\theta_i<1/(1-d)$. If $D_i-D_j$ is timelike, then

$$\kappa(D_i-D_j)\ge C.\tag{4}$$

All edges of the path are short since $\theta$ is strictly increasing along arrows. Now

$$\kappa(D_i-D_j)=c(\eta_j-\eta_i)(\xi_i-\xi_j).$$

Both differences are positive: the other possibility contradicts $\theta_j>\theta_i$. Along a path with internal degrees two, the consecutive differences in $\eta$ multiply by $r$ and the consecutive drops of $\xi$ multiply by $r^{-1}$. Thus both differences dominate their counterparts on the first edge $i\to h$. It suffices to bound $c(\eta_h-\eta_i)(\xi_i-\xi_h)$.

Repeat the increasing-difference proof of (2), now beginning with $u_1-u_0=\eta_h-\eta_i$ along $i\to h$, without requiring this to be the only outgoing edge. Continue to the first vertex $k$ of degree different from two. It gives

$$\eta_h-\eta_i\ge e\frac{\eta_k}{w(k\rightsquigarrow i)}.$$

In the opposite quiver start with $h\to i$ and the positive difference $\xi_i-\xi_h$. Continuing to the first vertex $l$ of degree different from two gives

$$\xi_i-\xi_h\ge e\frac{\xi_l}{w(h\rightsquigarrow l)}.$$

The two traversals in the denominators overlap on exactly the edge $h\to i$ of weight $r$ in the original graph. Their union is the path from $k$ to $l$ through that edge, possibly with identical endpoints as in (1). Thus their product is $r w(k\rightsquigarrow l)$. Apply (1) to get (4).

## 4. A balanced direction, with no grid of walls

Take a timelike real root $v$, or a contact-two difference. The latter is timelike and sign-coherent in every source/sink basis by the argument in §4 of the main note: for the nonvanishing argument it suffices to choose any wall-free chamber, in which the minimum simple height is strictly positive. Replace $v$ by $-v$ if needed so $av>0$ and $bv<0$. Take $u=-av/bv$. Then

$$H_u(z)=\sqrt{c/u}\,(az-u\,bz),\qquad H_u(v)=2\sqrt{\kappa(v)}.$$

Pass to a simple basis in which $H_u$ is nonnegative, using the wall theorem. The vector $v$ is nonnegative integral in this basis. We examine its support.

* A timelike simple in the support gives $H_u(v)\ge2\sqrt C$ by (3) and the arithmetic-geometric mean inequality.
* For a spacelike simple $s$ in the support with level $z=as/bs$ outside $u(\sqrt{1-d},1/\sqrt{1-d})$, we have
  $$H_u(s)=2\sqrt{-\kappa(s)}\sinh(|\log(z/u)|/2)\ge\sqrt t\,d/2,$$
  using $-\log(1-d)\ge d$.
* Otherwise every simple in the support is spacelike with level in that short interval. Put all these roots in **one Euler-dual basis up to signs** by the one-period property. In this other orientation their levels equal $\theta_i/r^2$, so any two are within a ratio $1/(1-d)$. We next show the original support induces a matching.

In the dual basis the symmetric pairing between distinct $D_i,D_j$ is the sum of the numbers of directed paths from $i$ to $j$ and from $j$ to $i$, since its Euler matrix is $E^{-T}$. In particular, if two support indices are connected by such a path their duals must carry opposite signs: the original simple vectors have nonpositive pairings. Since $H_u(D_i)$ has sign $u-\theta_i/r^2$, a path between support indices goes from a positive **coefficient sign** for the signed dual to a negative one. This holds even on the wall: the two levels are strictly ordered, so at most one can be exactly $u$. Every edge of the path is short. There cannot be two distinct paths between the same indices by the no-branching property. Two reachable support indices from the same one would be successive on the same directed chain, and so would be connected despite having the same sign. The reverse argument excludes two support predecessors. Thus the induced support diagram in the original simple basis consists of isolated vertices and single edges.

A nonzero vector supported there cannot be isotropic. An integral vector with positive coefficients on its support and squared length two must therefore be a single vertex or the sum of the two ends of one edge: each component contributes a positive integer to half the squared length; on one edge that integer is $x^2-xy+y^2=(x-y)^2+xy$. A single vertex was assumed spacelike. In the remaining case $v=D_i-D_j$ and (4) applies.

Consequently $\kappa(v)\ge\min(C,t d^2/16)=t d^2/16=(r-1)^5/(16r^7)$. This proves the claim.


## Exact checks

From this directory run `python3 -I -B check_mass.py` for the separate cofactor and root checks, and `python3 -I -B -u check_projected.py --full` for both versions of the decision algorithm. The first script tested 4,487 connected indefinite systems, including 71,822 principal deletions, 53,666 paths with bivalent interiors (1,140 closed), 1,294 short timelike paths, and 5,997 isotropic examples. These finite checks are not formal verification.
