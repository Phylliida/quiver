# Two shortcuts after v4

Working arguments, not changes to the released solvers or Lean proofs. The first is a drop-in proof replacement. The second is an alternative *implementation* of the indefinite branch of the [v4 atlas](../proof-map-v4/index.html). It uses the existing Taylor test (`ExactRoot.dominance_test`) and the one-point idea; the point is to use them together **before** choosing the order, with no general real-root algorithm.

## 1. One matrix for the flows and the cofactors

In the acyclic realization let $E=I-N$, $r>1$, $p=1+r$, and let $\eta,\xi$ be positive right and left nullvectors of $E+rE^\top$. Conjugating by $\operatorname{diag}(\eta)$ gives the row Laplacian $pI-C$, where

$$C_{ij}=(N+rN^\top)_{ij}\eta_j/\eta_i,\qquad \sum_j C_{ij}=p.$$

On an edge of multiplicity $m$, $C_{ij}C_{ji}=rm^2$. In particular each nonzero entry is at least $r/p$. This is the matrix used for the small-excess argument in v4 (`current`).

**Cofactor in three steps.** Delete row and column $k$, and read $e_k=0$ in the remaining coordinates. Row $i$ is $\sum_j C_{ij}(e_i-e_j)^\top$. Expand by multilinearity, choosing one outgoing step $i\to j$ at each $i\ne k$. A directed cycle makes the corresponding rows sum to zero. Otherwise all steps lead to $k$, so ordering by distance to $k$ gives a unit triangular determinant. Thus the diagonal cofactor is the sum of the products for trees directed toward $k$. One tree gives the lower bound; all choices, including nontrees, give the upper bound:

$$2^{1-n}< (r/p)^{n-1}\le \operatorname{adj}(E+rE^\top)_{kk}\le p^{n-1}.$$

Here $n>1$. Diagonal conjugation did not change the principal minor. In particular we can normalize $\operatorname{adj}(E+rE^\top)=\eta\xi^\top$ with **positive** factors before using determinant differentiation.

**The same flows.** Put $\pi_i=\eta_i\xi_i$. Then $\pi^\top C=p\pi^\top$. The weights $\pi_i C_{ij}$ are exactly the earlier balanced flows with both indices reversed. With $\theta_i=\eta_i/\xi_i$, their forward/reverse ratio on $i\to j$ is $\theta_j/(r\theta_i)$. Time reversal $C^*_{ij}=\pi_j C_{ji}/\pi_i$ is the other current matrix, $(rN+N^\top)_{ij}\xi_j/\xi_i$. No reversibility assumption is needed. Keep the existing extremal-ratio argument for the strict arrow inequality.

## 2. Propose an order; certify only the ordered problem

**Claim.** In the scheduled single-threshold proof one can dispense with trace signatures, squarefree separation, separate sign queries for Laurent cofactors, and the extra precision of the pre-order variant. One dyadic point of $O(n^4(s+1))$ denominator bits suffices for the switches and for the entire descent. The order-finding and numerical preparation below cost $O(n^6(s+1))$ rational operations; the full paper bound remains $O(n^7(s+1))$ on polynomial-bit operands. This is a decision algorithm, not a general root isolator and not necessarily the same rejection trace on NO inputs.

### Why a shifted polynomial works

On a YES input in the indefinite branch, the hidden acyclic Coxeter transformation $\Phi$ has simple largest real eigenvalue $r>1$. In fact all eigenvalues have modulus at most $r$. **No additional spectral theorem is needed:** take one chamber off the walls, with simples $v_i$ and height $h=a-ub$ strictly positive on them. In this basis every $\Phi^m v_i$ is an integral root of one sign, so for $m\ge0$,

$$\|\Phi^m v_i\|_1\min_j h(v_j)\le |h(\Phi^m v_i)|=|r^m a(v_i)-ur^{-m} b(v_i)|=O(r^m).$$

Apply the induced norm bound to a complex eigenvector and take $m$-th roots. This only uses the qualitative wall theorem. The same argument gives a useful elementary corollary: eigenvalues on the peripheral circle are semisimple, since a nontrivial Jordan block violates this bound.

Let $f$ be its monic characteristic polynomial. Then

$$\text{all coefficients of } f(x+T)\text{ are positive}\quad\Longleftrightarrow\quad x>r.$$

Indeed for $x>r$ each real linear and conjugate quadratic factor has positive coefficients. For $x\le r$ there is a nonnegative root in $T$. Moreover $f(r+T)$ has zero constant and **all other coefficients positive**: factor off the simple root $T$ and use $\Re z<r$ for every other root. This does not require strict dominance in modulus.

### A single algorithm

Write $M(t)$ for the tree-normalized Laurent pencil, $S=M(1)$ and $B$ for the input. Use the same disconnected, acyclic and PSD branches as before. For a connected indefinite component do the following. Failed requirements reject.

1. **Predict.** Interpolate the polynomial $P$ of degree at most $n$ from $\det M(1),\ldots,\det M(n+1)$. These evaluations are rational. Do **not** presume the Laurent determinant is an ordinary polynomial on an arbitrary trial. On YES, by the gauge lemma, $P=f$.
2. **Bisect.** Take $D=2^{n(s+1)+2}$. Starting from $[1,D]$, bisect to the width specified below. At a midpoint $x$, retain the left half if every coefficient of $P(x+T)$ is strictly positive, the right half otherwise. Call the final interval $[l,b]$. On an arbitrary trial this need not track any root.
3. **Propose.** Invert $M(b)$ or reject if singular. In a column containing an entry of globally greatest absolute value take the ordinary rational signs. Require full support and call the sign diagonal $J$. Form $(JSJ-B)/2$ and topologically sort as in v4. Reconstruct the actual unitriangular companion $U$ from the resulting order and $B$; check agreement with the proposed companion after reindexing.
4. **Certify independently.** For the *actual* $F(t)=\det(U+tU^\top)$ require

   $$\operatorname{signcoeff} F(l+T)=(-,+,\ldots,+),\qquad F(b)>0.$$

   The first condition makes $F$ strictly increasing on $[l,\infty)$, starting negative. Thus its largest real root is simple and belongs to $(l,b)$, above one. No assumption about the predictor is needed. Equivalently one can also require $F=P$, but this is redundant for soundness.
5. **Use the same $b$.** Form $K(b)=-F(b)U^\top(U+bU^\top)^{-1}U$. Test the anchor, expanding-row signs and *all* subsequent spectral predicates by the certified decoder below, not by raw signs. Keep rational residuals for later calculations. Run the scheduled projected descent and require the same endpoint checks. In particular, step 3 is never a substitute for the expanding-row sign test.

### Why the same precision works throughout

Use the bounds of [the cached arithmetic note](../CACHED-ARITHMETIC.md) and v4 `storedwidth`, `querypoly`. To be explicit, for $\sigma=s+1$, $\beta=\max|B_{ij}|$, put

$$\begin{aligned}
k&=27n(n\sigma+2),& R&=4\cdot 2^k,& N_0&=20000n^7\sigma,\\
X&=3(N_0 R^2)^{4n},& Y&=100(1+\beta)X^3+100RX,\\
C_0&=2+n^2(1+\beta)^2 n!(2+\beta)^n,& d&=8(n+1),\\
Q&=2^d(100YC_0)^4,& V&=2+(d+1)Q(1+D)^d.
\end{aligned}$$

Bisect until $b-l<1/(4V^n)$. If $r$ is the largest root of an ordered polynomial as above, all its conjugates are bounded by $D$: the absolute row sums of $U^{-1}$ are at most $(1+\beta)^{n-1}$ by backwards substitution, and the Coxeter row sums at most $n(1+\beta)^n<D$. On YES a compatible order exists before we know it; on any surviving trial an order is now in hand.

For any integral polynomial $g$ of degree $\le d$ and coefficient one-norm $\le Q$, either $g(r)=0$ or $|g(r)|\ge e:=V^{1-n}$ by the algebraic integer norm. The derivative bound $V$ on $[1,D]$ gives error $<e/4$ throughout a final bracket containing $r$. Decode absolute values below $e/2$ as zero; otherwise use the sign.

**No false rejection at the bracket.** On YES, bisection tracks $r$ strictly: it is irrational, since $f$ is monic integral with constant one and $r>1$. All Taylor coefficients $[T^j]f(x+T)$ are integral polynomials in $x$ of coefficient norm at most $2^n n!(2+\beta)^n$. Thus the nonconstant coefficients stay positive throughout the final bracket. Since $f(r)=0$ and $f'$ is positive there, $f(l)<0<f(b)$. After the correct switch we have $F=f$, so step 4 passes.

**No false rejection at the switch.** This is the only place requiring accurate Laurent signs, and only on YES. Use the compatible order in the proof. In the gauge $M(t)=D_g(t)(U+tU^\top)D_g(t)^{-1}$ the diagonal entries of $D_g$ are $(-t)^{d_i}$. On tree edges the exponents differ by at most one. Hence $|d_i-d_j|\le n-1$ and

$$G(t)=t^{n-1}\operatorname{adj}M(t)$$

has integral entries of degree at most $3n-3$ and coefficient one-norm at most $(n-1)!(2+\beta)^{n-1}$. This is a **linear** degree bound, needed only for analysis; no cofactor polynomial need be constructed.

At $r$, $G(r)$ is nonzero of rank one. At $b$, $G(b)=b^{n-1} f(b) M(b)^{-1}$, with a common positive factor. Some entry has magnitude at least $3e/4$ at $b$; any entry vanishing at $r$ has magnitude below $e/4$ there. Thus the largest entry in modulus selects a column nonzero at $r$. By the existing passing-order argument, every nonzero right kernel column has full support. Every sign in that column is therefore correct **without decoding**. No corresponding left-support proof is needed. The topological sort gives a passing order with a frame, as in v4.

**On NO inputs.** Steps 1–3 use only a bounded rational computation. Success of step 4 supplies the actual ordered root. The scale, width and query estimates use only that spectral data, the triangular matrix and the projection tests. They do not use that the predictor was right. A first discrepancy in the remaining ideal and rational trials would still be a query in their common history, bounded by the same $d,Q$, including a rejected proposal. The decoder excludes it. Soundness still follows by reversing the accepted exchanges and invoking the signed-frame criterion for the actual order.

**Work.** The tree exponents have size $O(n)$ even on NO inputs. The $n+1$ Laurent evaluations and interpolation have polynomial widths by determinant expansion, clearing denominators and consecutive-site interpolation. An arbitrary predictor has polynomial-width rational coefficients; no root bound for that predictor is used. Taylor shifts via Horner with $T+x$ take $O(n^2)$ rational operations per step. Since $\log V=O(n^3\sigma)$, the number of bisections and dyadic denominator bits is $O(n^4\sigma)$. Construct the ordered check by ordinary determinant interpolation at $n+1$ sites. Exact rational inverses use cubic elimination with reduced entries bounded by ratios of minors. The two inversions at $b$ are nonsingular on YES and may reject cleanly otherwise. Including tree work these stages fit $O(n^6\sigma)$ rational operations on polynomial-bit operands. Apply v4's existing cached descent and insertion estimates for the total.

### Finite checks and scope

`check_taylor.py` tests the proposed bisection and switch at a **test precision**, not the worst-case budget. It compares signs up to global negation with the earlier algebraic implementation. It also checks the rooted-tree expansion on small weighted row Laplacians. These are checks of particular claims, not a test of all branches or a formal proof of this combined algorithm. The Taylor predicate itself is already used in the project (see `lean/QuiverMutation/ExactRoot.lean`); the proof above is a proposed way of removing machinery from the paper.
