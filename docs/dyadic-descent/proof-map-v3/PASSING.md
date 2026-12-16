# Passing orders without sink rounds

[Atlas v3](index.html) · [passing-order proof](index.html#tab=list&goal=twotest&read=twotest&part=selector&sort=route&route=orbit.published.dual.brtbridge.pivots.etrule.gamefree.rawK.seedtail) · [independent mutation corollary](index.html#tab=list&goal=braidlaw&read=braidlaw&part=law&sort=route&route=orbit.published.dual.brtbridge.pivots.etrule.gamefree.rawK.seedtail) · [Lean supplement](Lean/QuiverMutation/Plane/V3.lean)

## The argument I would use in the paper

Fix a connected indefinite acyclic realization, in source-first order, with Euler matrix $E=I-N$ and arrow matrix $B_E=E^\top-E$. Put $\Phi=-E^{-1}E^\top$. Let $\Phi\eta=r^{-1}\eta$, $\eta>0$, $r>1$, and $a=\eta^\top E$. We use the already established facts that $a\Phi=ra$ and for every real root $v$, $av\ne0$ and $\Phi^m v$ has the sign of $av$ for all sufficiently large $m$.

**Claim.** For every labelled $B$ reached by a finite mutation word from $B_E$, there is a fixed integral basis $V=(v_1,\ldots,v_n)$ such that

$$\binom{B}{\Phi^m V}$$

is a principal-coefficient seed for every sufficiently large integer $m$, up to matching the mutable labels. The simple coordinate axes stay fixed. This does not assert that the unshifted $V$ is itself a seed.

**Base case.** Take $V=I$. The equations $ra_i=(N\eta)_i-\eta_i$ and $a_j=\eta_j-(N^\top\eta)_j$ give, for each arrow $i\to j$,

$$a_i\le0\quad\Longrightarrow\quad \eta_j\le(N\eta)_i\le\eta_i\le(N^\top\eta)_j\quad\Longrightarrow\quad a_j\le0.$$

So a negative sign cannot precede a positive one along an arrow. In the topological order, all negative-positive inversions of the eventual column signs are nonedges. The columns $\Phi^m e_i$ are real roots with Euler matrix $E$, hence same-sign pairs are obtuse. Commuting those inversions gives a positive-first Coxeter factorization. By Speyer–Thomas, Theorem 1.4, the columns form a seed. Labelling the mutable vertices by those columns recovers the top block $(\Phi^m)^\top B_E\Phi^m=B_E$ by skew transport.

**One mutation.** Suppose the claim holds. Choose one realizing exponent. Since the seed columns are real roots and $\Phi^{-m}$ belongs to the Weyl group, the $v_i$ are real roots. Thus for all sufficiently large exponents the pivot sign is the same $\epsilon=\operatorname{sgn}(av_k)$. Let $T$ equal the identity off row $k$, with

$$T_{kk}=-1,\qquad T_{kj}=[\epsilon b_{kj}]_+\quad (j\ne k).$$

Mutate the realizing seed at the vertex labelled $k$. The new top is $\mu_k B$ and the new bottom is

$$(\Phi^m V)T=\Phi^m(VT).$$

This proves the claim by induction. In particular, the sign of the *next* pivot is not assumed in this step. It will be determined from actual seeds realizing the new template.

**Take one last seed.** For large $m$, put $C=\Phi^m V$. Then the signs of its columns are the signs of $aC=r^m aV$. Choose a signed seed order and put its columns in that order. Its Euler matrix $U=C^\top E C$ is triangular, its periods are the prescribed ones, and $\Phi C=Cc_U$. Consequently $aC$ is an expanding eigenrow for $c_U$ satisfying the sign test. This is the required compatible passing order. The Laurent kernel switch now recovers the labelled companion and a topological sort recovers an order.

The input path, the realizing seeds and the exponent are **existence witnesses only**. In particular, no mutation word or bound on the required shift is needed in the bit-cost argument. The wall theorem still uses reflections at sources or sinks to describe chambers. What disappears is the *second* procedure of running through sink rounds to stabilize a seed, together with its exceptional cases.

## A separate consequence: how the selected companion mutates

This part is a paper argument, not claimed as a Lean theorem. It is not a premise in the recognition proof.

For a mutation-acyclic quiver on the connected indefinite branch, write $U_*(B)$ in the **original vertex labels**. Set $U=U_*(B)$. An aligned realization in those labels gives $U=C^\top E C$ by uniqueness of the Laurent switch. The expanding row has a distinguished sign, not just a line: choose $z>0$ in $\ker(U+rU^\top)$ and set $\lambda=z^\top U$. The two triangular solves applied to the passing row $aC$ identify $\lambda$ with $aC$ up to **positive** scale. The opposite sign would give a negative kernel vector in those solves and cannot pass. Here $z$ is in the companion gauge, not the raw tree gauge.

With $\epsilon=\operatorname{sgn}\lambda_k$ and $T$ as above, the selected objects after one mutation satisfy

$$U_*(\mu_kB)=T^\top U_*(B)T,\qquad \lambda'\sim_+\lambda T,\qquad z'\sim_+Tz.$$

Indeed, append $k$ to the chosen word and use a common large exponent. Both $C$ and $CT$ are then aligned and their two labelled Euler matrices are the selected ones. Take the congruence, evaluate $a$ on both lists, and use $T^{-1}=T$. The notation $\sim_+$ allows a positive scalar. No claim of equality of normalizations after a loop is needed.

### A small diagnostic

In the double-arrow chain $1\to2\to3$, the natural companion is $E$. At $r=3+2\sqrt2$ one positive kernel column is $(2,1+r,2r)^\top$. Thus the row $(2,r-3,-2)$ prescribes a **negative** update at vertex 3, whereas the identity seed would prescribe a positive one. The former gives

$$T=\begin{pmatrix}1&0&0\\0&1&0\\0&2&-1\end{pmatrix},\qquad T^\top E T=\begin{pmatrix}1&-2&0\\0&1&0\\0&-2&1\end{pmatrix}.$$

The latter only negates the last column of the basis, giving $+2$ at position $(2,3)$ instead of $-2$ at $(3,2)$. Both Euler matrices have the correct skew part, but only the former is selected. This is why we translate **before** mutating.

### Connection with the Neville–Thomas draft

I used the supplied [draft](../../../spth.tex) for its linear-order viewpoint: in particular `lem:run of sigmas ExceptionalSeq`, `thm:proper mutation braid group`, `good-order`, and `lem:orientations from J`. In the skew-symmetric case the pivot's intrinsic sign gives a concrete linear move. The atlas proves the needed ordering assertion directly, so it does not require the unpublished draft as a black box.

For a positive pivot, all its outgoing neighbors are later. If a later incoming neighbor forced itself before a later outgoing neighbor in the order constraints, take a shortest such path in the suffix. It has no chord and no interior pivot neighbor. The starting term is negative, so all terms are negative by the signed inequalities; the path's arrows point forward. Closing the path through the pivot would give a mixed chordless cycle of signed period one, not zero. Thus the predecessor closure of the outgoing neighbors in the suffix contains no incoming neighbor. Bring that order ideal forward by swapping nonneighbors, slide the pivot right across it and negate the pivot. The resulting labelled column change is exactly $T$. For a negative pivot reverse the arrows and order and negate the signs. This uses the signed braid calculation but gives an intrinsic choice of sign for this particular class.

## Status and references

- The proof of existence and the recovery of an order by the actual `Laurent.orderP` are checked in `Plane.V3.passing` and `Plane.V3.order_complete`. The extra cost theorem in the bundled library still references the old selection argument. The two are not silently substituted in the formal graph.
- The [axiom audit](audit.txt) and [dependency comparison](closure.txt) distinguish the two results. The new selector closure does not use the former existence or sign-stability theorem, the former dual-sign proof or `perron_limit_plus`. [The transport checker](check-transport.py) tests the additional corollary independently of the seed-transport proof.
- Published inputs relevant here: [Speyer–Thomas, Theorem 1.4](https://arxiv.org/abs/1203.0277), [Igusa–Schiffler, Theorem 4.1](https://arxiv.org/abs/0901.2590) for the frame bridge, and [Neville](https://arxiv.org/abs/2409.17832) with [Fomin–Neville](https://arxiv.org/abs/2406.03604) for the period route. The atlas also includes the direct period proof. The extra transition assertion is not attributed to any of these papers as a published result.
