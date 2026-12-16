# Where the sharp arithmetic argument fits after v3

Working note, 2026-12-15. Compare [the v3 atlas](proof-map-v3/index.html) (`sharp`, `bill`, `signature`) and [the cap-free addendum](manuscript/cap-free/main.pdf), especially §§4–5. This note gives two optional variations on the latter proof. Neither is a new stopping test or a formal cost theorem.

**Scope.** Take the scheduled, single-threshold algorithm, without prefix shadows. Let $s$ be the bit length of the maximum multiplicity and $S=s+1$. The addendum separates three claims:

- The previously checked `Free.projected_in_P` bounds a bit-weighted charge for the whole Lean driver.
- `Free.Scalar.all_descents_seven` bounds the sum of the scalar charges for indefinite descent by $20000n^7 S$, on both verdicts. It does not bill the other branches or implement the rational sign oracle below.
- The additional paper claim concerns an implementation of the entire decision algorithm with $O(n^7 S)$ rational operations and comparisons on polynomial-bit operands. The word “rational” matters. Both the new Lean files and the addendum came after the v3 snapshot was frozen.

Keep v3's qualitative termination argument independent of the following estimates. All numbers used for accounting are upper bounds for analysis or precision, not reasons to reject.

## One potential for the column widths

The [collaborator’s current formalization journal](stop-free/lean-journal.md) also proposes this weight jump. Here is a version with a product potential. It only uses the scale and sweep count of §4, not any arithmetic implementation assumption.

Put $\beta=\max|b_{ij}|$, $r>1$ the checked spectral root, $\tau=(r-1)/(1+r)^{2n+2}$, and $q$ the absolute diagonal entry of the anchor in $K$. Divide heights by the freezing threshold $\ell=(1-1/r)\tau\sqrt q$. Let $R\ge 2$ dominate the normalized initial heights and the absolute multipliers of **accepted** ordinary moves. Take, for example, four times §4's $2^k$, with $k=27n(nS+2)$. Here $R$ is an upper bound, not a quantity estimated from the trajectory. The anchor test gives $q\ge\tau^2$; the two-coordinate bound gives the multiplier bound even for a stationary pivot. The determinant estimates give $\log R=O(n^2 S)$, with no YES assumption. Let $N\ge1$ bound the number of accepted crossings, e.g. $20000n^7S$.

The useful observation is that a column below height one may **act** but cannot **change**. Give it weight one and make a large jump in the weight at height one:

$$w(t)=\begin{cases}1&t<1,\\NRt&t\ge 1.\end{cases}$$

Write $w_i=w(h_i)$ in these normalized units, $P=\prod_i w_i$, $M=\max_i\|v_i\|_1/w_i$. The single potential $P^4 M$ dominates every column norm. We claim that it increases by at most a factor $1+1/N$ per accepted crossing. Write $F=P/P'\ge1$, where primes denote the new state. It suffices to bound $M'/M$ by $(1+1/N)F^4$. Swaps do not affect the potential.

- **Small pivot.** Its norm is at most $M$. The target, if changed, has old height $y\ge1$. Thus its new norm is at most $M(w(y)+R)\le (1+1/N)Mw(y)$. Divide by the new weight. This is the only case where the extra factor is needed, and includes height zero.
- **Ordinary move with pivot height $x\ge1$.** Write $y'$ for the new target height. If there is no flip and $y'\ge1$, then $cx=y-y'$ and the normalized growth factor is at most $2F-1\le F^2$. Otherwise $cx\le y+y'$ and the factor is at most $3F$. Here $F\ge2$: either the flip halves the height or the target falls to weight one. Thus $3F\le F^3$.
- **Division.** In these units $y>x>d=y-x\ge1$ by the close-pair rule and the gap test. Put $m=\lfloor x/d\rfloor$. Both new weights are at most $NRd$, so $F\ge xy/d^2>2$. Each new norm is at most $(2m+3)MNRy\le 5MNRxy/d$. Divide by its new weight and use the *other* new weight's bound $NRd$ to obtain at most $5MF\le MF^4$. A zero remainder poses no exception.

Initially $M\le1$ and $P\le (NR^2)^n$. Consequently, throughout the ideal run,

$$\max_i\|v_i\|_1\le (1+1/N)^N(NR^2)^{4n}\le 3(NR^2)^{4n}=:X.$$

This gives the same $O(n^3 S)$ bit width as §5, without partitioning the run into stretches. Do **not** apply the accepted multiplier bound to the last rejected ordinary proposal. Instead $|c|\le(2+\beta)X^2$ by bilinearity, so the proposed vector still has that order of bit width. Division probes, even in an unsuccessful proposal, have multiplier $O(R)$ by the pretest. Initial failures only involve the initial columns and fixed data.

## Optional common rational point, including the Laurent column

If the objective is a clean operation count rather than minimal precision, the selector can also use the rational point from the descent. This costs an extra factor of $n$ in the **sufficient precision**, but not in the final operation bound. The original version in §5 is more economical in bits.

Before recovering any order, check the Laurent determinant after undoing its shift. Require a monic integral polynomial $f$ of degree $n$ and constant one. To isolate the largest real root $r>1$ and check simplicity use the trace forms of v3 (`signature`). Take a root modulus bound $D_0=1+n!(2+\beta)^n$. The squarefree discriminant bound gives $O(n^2\log D_0)=O(n^4 S)$ interval halvings. Each needs $O(n^3)$ rational operations for its signature. The simplicity check uses the derivative. No signs of Laurent cofactors are needed yet.

For subsequent decisions consider the ideal run with exact signs at $r$. Every sign query has a representative $g\in\mathbb Z[t]$ with

$$\deg g=O(n^2),\quad \log(2+\|g\|_1)=O(n^3 S).$$

The shifted cofactors have degree $O(n^2)$ and determinant-expansion coefficient bound; their shift is positive at $r$. For the ordered trial, check characteristic agreement before running descent. All possible fixed rows have the same coarse bound independently of the permutation or choice of anchor. The preceding column estimate and the polynomial tests of `bill` give the bounds for everything later. For instance, with $n\ge 1$, take $Y=100(1+\beta)X^3+100RX$ for the new $X,R$, and use a uniform row-coefficient bound $C=2+n^2(1+\beta)^2 n!(2+\beta)^n$ in place of the measured maximum. Enlarge the maximum degree to $d=8(n+1)^2$ and take $Q=2^d(100YC)^4$; this also covers shifted cofactors. All of these constants can be fixed before knowing the permutation.

Let $V=2+(d+1)Q(1+D_0)^d$. It bounds $|g|$ on all conjugates and $|g'|$ on the refinement interval. Then $|g(r)|$ is zero or at least $V^{1-n}$ by the nonzero algebraic-integer norm. Refine once to a dyadic $r_0$ within $1/(4V^n)$ of $r$. A value $|g(r_0)|<V^{1-n}/2$ decodes to zero; otherwise take its sign. Do this for each actual test, not by replacing an entire comparison with an unguarded approximate inequality. In particular the algorithm still recognizes exact wall ties.

Here $\log V=O(n^4 S)$, so $O(n^5 S)$ sign bisections suffice. The unique root in the isolating interval is simple, with positive sign immediately above it. At any midpoint greater than one, the sign of $f$ chooses a half (a rational root above one is impossible). Thus each refinement costs only $O(n)$ by Horner's rule. The refinement total is $O(n^6 S)$, below the target. Initial arithmetic for determinants, interpolation and the semidefinite branch is as in §5.

Evaluate the shifted cofactors and, once the order is known, the two fixed rows at this same point. Maintain the two evaluations by exact integer column updates, with **no rounding after a move**. Test projection and centrality predicates after clearing positive denominators. All evaluated polynomials have denominators dividing the denominator of $r_0$ raised to $d$. A common dyadic representation or reduced rational arithmetic suffices. A first differing answer is impossible because at that step the queried polynomial is the one in the already bounded ideal run. Hence the scalar operation count transfers to rational arithmetic, including on NO inputs.

For a short proof of membership in P alone, neither refinement is necessary: v3's original per-step width estimate and polynomial-time exact sign comparisons suffice.
