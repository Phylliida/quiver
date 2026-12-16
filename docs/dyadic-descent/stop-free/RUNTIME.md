# Counting the cost of projected descent

**Update for the single-threshold variant.** See [the addendum, §§4–5](../manuscript/cap-free/main.pdf) and [its source](../manuscript/cap-free/seven.tex). With $s$ the bit length of $\beta$, the cached-scalar descent bound improves to $O(n^7(s+1))$, without a $\log n$ in the input parameter. `QuiverMutation.Plane.Free.Scalar.all_descents_seven` verifies the summed descent charge (run `lake build QuiverMutation.Plane.Free.ScalarAudit` in `lean/`). Section 5 gives a separate paper argument for the same order of **rational operations** for an entire implementation. This does not replace the bit estimates below.

Working estimates for the algorithm of [When small heights stop changing](projected.pdf) without optional shadows. All three `projected.py` mass tests admit the same coarse estimates. See also the [single-threshold proof](short.pdf), implemented as `--simple`. These are upper bounds, not predictions, and the bit bound below uses a different implementation of the exact comparisons. It is not a bit-cost analysis of CPython's `Fraction` or of the original prefix-only solver.

Let $n$ be the rank, $\beta$ the largest input arrow multiplicity, and $b=\lceil\log_2(2n(1+\beta))\rceil$. Assume $n\ge2$; disconnected inputs can be treated componentwise and the bounds summed. Write $\widetilde O$ for suppression of logarithmic factors.

| Quantity | Worst-case upper bound |
|---|---:|
| Epochs | $O(n^3 b)$ |
| Sweeps | $O(n^5 b)$ |
| Adjacent crossings (including swaps; a division counts once) | $O(n^6 b)$ |
| Dense descent with cached scalar projections, in arithmetic operations | $O(n^7 b)$ |
| Descent with fresh polynomial projections as in the prototype, in coefficient operations | $\widetilde O(n^8 b)$ |
| Bit operations, with the certified arithmetic described below and fast integer multiplication | $\widetilde O(n^{10} b^2)$ |

The first three estimates include unsuccessful runs; the last three are different cost models, not additional factors to multiply together. The two descent arithmetic counts include comparisons, treating a scalar or coefficient operation as one, not charging the bit cost of its operands. The last row includes the front end and the semidefinite branch. For the cached model, a scalar comparison is an exact sign at the chosen root.

## Where the powers come from

Use $r=\rho$, $q$, $W$, $l$, $\mu$, $T$ as in §2 of the supplement. Here $h=A+F$, $\mu=\sqrt{q L}$, $l=(1-1/r)\mu$, $W=\max_i|h(e_i)|$, $T=W+\sqrt{q(1+r)^{n-1}}$. For analysis set

$$J=1+\log_2(2+T+1/l),\qquad J=O(n^2 b).$$

To check the estimate, the monic degree-$n$ polynomial $f=\det(U+tU^T)$ and the entries of $K(t)=-U^T\operatorname{adj}(U+tU^T)U$ have coefficient sums in absolute value at most $2^{O(nb)}$ by expansion. Thus $\log(1+r)=O(nb)$. For any nonzero value $P(r)$ of an integer polynomial of degree $d$ with coefficient sum at most $2^a$, both its size and reciprocal are at most

$$2^{O(n a+d n b)}.$$

Indeed the product of $\max(1,|z|)$ over the conjugates $z$ of $r$ is at most the Mahler measure of $f$, hence at most its absolute coefficient sum (Jensen's formula). Multiply the bounds $|P(z)|\le2^a\max(1,|z|)^d$, using the nonzero integer norm for the reciprocal estimate. Apply this to $q$ up to sign, $f'(r)$ and the rows. For $r-1$ the reciprocal costs only $O(nb)$ bits. Substitution in either row of the table in §2 proves the estimate for $J$; in particular $Z=\sum_{i=0}^{n-1}((1+r)^2/r)^i$ has logarithm $O(n^2 b)$.

For `--uniform` and `--simple` (take $L=\tau^2$ for `--simple`), on passing the initial column checks, $q=|\kappa(e_1)|\ge L$. Substitution gives the sharper $J=O(n(b+\log_2 r))$. When $r$ is polynomial in $n(1+\beta)$, this saves a factor of $n$ in the first three rows and the cached descent arithmetic count; it is not a general bound on $r$.

Each label can be charged for at most $O(J)$ halvings because a height below $l$ cannot be changed on an accepted step. Thus there are $O(nJ)$ epochs. The barrier argument gives at most $1+\binom n2$ sweeps per epoch and each uses at most $n-1$ crossings. These give $O(n^3J)$ sweeps and $O(n^4J)$ crossings.

One sweep takes $O(n^2)$ time to find the pair by scanning, plus $O(n)$ per crossing to update the two columns, Gram rows and order. Priority sorting at epoch entry is cheaper. The projected rows can be updated on the same two columns by the same integer linear combinations. The extra search for a division is inexpensive in aggregate. If the two heights are $x<y<2x$, the gap $d=y-x$ passed the test $d\ge 2\mu>l$ and both output heights are at most $d$. Hence $k=\lfloor x/d\rfloor\le y/d$. Charging $\log_2(k+1)$ to the logarithmic decrease of the taller label's height **capped below at $l$** costs $O(nJ)$ in total: $y/d>2$ and the decreases telescope. A final unsuccessful proposal costs another $O(J)$ comparisons. This proves $O(n^5J)$ dense arithmetic operations.

In `projected.py`, however, `check_projection` recomputes two row products on integer columns and multiplies and reduces polynomials. With degree below $n$ this costs $O(n^2)$ coefficient operations per crossing. The squarefree factor defining the arithmetic has coefficient width $O(nb)$ by the Mahler bound above. Reducing a degree-$O(n)$ expression adds at most $O(n^2 b)$ coefficient bits by monic division. A sign query may use a rational polynomial gcd (quadratic coefficient count by summing degree drops), plus interval evaluations. Refinement is shared over the run. With the width argument below, the total number of bisections for the descent is $O(n^4 b)$ and evaluating at a dyadic endpoint uses $\widetilde O(n)$ integer operations. In this arithmetic count, rational operations and integer gcds are unit charges. Thus a conservative count for this descent is $\widetilde O(n^8 b)$, not a bit-time guarantee for the interpreter.

## Why a column takes only $O(n^3 b)$ bits

Multiplying a worst-case growth factor over all crossings wastes several powers of $n$. Here is a sharper accounting, using only checks on the run, not a hidden frame. For a current column $v$ let $s_v=\max(l,h(v))$ and set

$$M=\max\big(1,\max_v\|v\|_1/s_v\big).$$

The total of the logarithms of all capped height ratios $s_{\rm old}/s_{\rm new}$ is $O(nJ)$ by telescoping. We show $\log M=O(nJ)$ as well. Call a column small when $h(v)<l$. It then remains unchanged, although it can move or act as pivot. There are at most $n$ additions to this set.

* In an unflipped ordinary crossing with nonsmall pivot, target height $y$ and new height $y'\ge l$, the norm of the new target is at most $M(2y-y')$. After normalization the growth factor is at most $2y/y'-1\le(y/y')^2$. If $y'<l$, use $2y/l$ instead. On a sign reversal the numerator is at most $M(2y+y')$, so use $3y/\max(l,y')$. The extra factors of two or three occur only on becoming small or halving a positive height above the floor, $O(nJ)$ times.
* In a division the two new norms are at most $M(2k+3)y$. Each new capped height is at most $d$ and $2k+3\le 5x/d$. Thus the growth factor is at most five times the product of the two capped height ratios. The factor five is harmless since every division halves the taller capped height.
* For a small pivot the ordinary update contributes at most the old target norm plus $c$ times a **fixed** small column norm, where $c\le2T/\mu$. Split the run into stretches between additions to the small set, charging a step creating a new small column to the preceding stretch. If $M_0$ is the initial normalized bound of the stretch, its fixed small norms are at most $l M_0$. Thus the update obeys $M'\le (s_{\rm old}/s_{\rm new})M+(2T/\mu)M_0$. The additive terms over a stretch of $m$ operations therefore cost at most a further factor $1+2mT/\mu$ in addition to the preceding multiplicative bounds (all at least one). Its logarithm is $O(J+\log n)$ since $m=O(n^4J)$. There are at most $n+1$ stretches.

Together with $M_{\rm initial}\le\max(1,1/l)$ this gives $O(nJ+n\log n)=O(n^3b)$ bits for entries of columns and therefore for Gram entries. One rejected proposal also has this order of width: the ordinary coefficient is an existing Gram entry and the division precheck bounds even a rejected quotient.

## A bit-cost implementation of the same decisions

This part gives an implementation estimate, **not** a claim that the script already uses this representation. Write $H=O(n^3 b)$ for the entry width just obtained. All scalar signs in descent are signs of integer polynomials at $r$, of degree $O(n)$ and coefficient width $O(H)$: use unreduced formulas, clear positive denominators, and substitute the current integer columns in the fixed rows. This includes the tests with $Z$ after multiplication by $r^{n-1}$, the mass and window inequalities, and all trial multiples in division. The conjugate estimate above separates nonzero values from zero by $2^{-O(nH)}$.

Use $P=O(nH)=O(n^4 b)$ fractional bits with a sufficiently large constant. Evaluate the fixed rows and factors with certified absolute error and keep the row values on current columns as dyadics, applying the same integer updates **without rounding those updates**. Thus the error is the error of the initial approximate row applied to the current integer column, not a compounded per-crossing error. Evaluating the fixed polynomials at an approximation to $r$ loses at most $O(n^2 b)$ bits by a derivative bound. Linear combinations and the constant number of products for any one comparison lose at most $O(H+n^2 b)$ further bits. Dyadic widths, including integer parts, remain $O(P)$. The precision can therefore make the error strictly less than one quarter of the nonzero separation bound: a value within half the bound of zero is exactly zero. Alternatively use local coefficient bounds, doubling precision and reevaluating the fixed rows on current columns when needed. This is a sign computation, not a rejection threshold.

With fast integer arithmetic, a crossing uses $O(n)$ operations on $O(H)$-bit integers plus a constant number on $O(P)$-bit scalars, hence $\widetilde O(nH+P)$ bits of work, excluding the separately amortized division search. Scanning costs at most $O(n^2 H)$ per sweep. Multiplying these costs by $O(n^4J)$ crossings and $O(n^3J)$ sweeps gives $\widetilde O(n^{10}b^2)$ bit operations. The $O(nJ)$ extra division comparisons and epoch sorts fit this bound.

For completeness the front end also fits this estimate:

* The shifted Laurent determinant and adjugate column have degrees $O(n^2)$ and absolute coefficient sums at most $2^{O(nb)}$. Use the prototype's signed radix evaluation and fraction-free elimination: $O(n^3)$ operations on $O(n^3b)$-bit minors, then unpack. Tree cycles cost at most $O(n^5)$ elementary scans. The companion adjugate uses $O(n^4)$ integer operations on polynomial coefficients of width at most $O(n^2 b)$ by matrix powering or the adjugate formula.
* The squarefree part of a monic $f$ has the same Mahler measure bound. Its nonzero discriminant gives root separation $2^{-O(n^2 b)}$: bound all other pair distances by twice the product of the corresponding $\max(1,|z|)$ and multiply. Use the trace-form method of draft 6.1 §8 to isolate the largest root above one and test simplicity in $O(n^2 b)$ bisections. Each signature takes $O(n^3)$ rational operations of width $O(n^3 b)$ by common-denominator clearing and the minor bounds (power sums up to order $O(n)$, dyadic endpoints of width $O(n^2 b)$). Bisection midpoints above one cannot be roots, since $f$ is monic with constant term one. Once simplicity is known, refine by signs of $f$ at $O(P)$ dyadic midpoints; exact Horner on integers of width $O(nP)$ costs $\widetilde O(n^2P^2)$ overall. Initial Laurent-column signs have degree $O(n^2)$ and coefficient width $O(nb)$, so the same precision suffices by the conjugate bound. Even exact Horner at the final dyadic approximation for $n$ such polynomials costs $\widetilde O(n^5P)$; round the resulting values to the chosen working precision.
* In the semidefinite branch the finite root argument of draft 6.1 Appendix B gives $O(n^4)$ total rounds; even $O(n^3)$ work per round fits, using bounded weights. The definiteness checks are smaller by the same minor estimates. An initially excessive weight is rejected before the insertion game.

This bit estimate is deliberately conservative. It uses a particular sufficient precision and charges the maximum relevant width at every crossing. It is neither a lower bound nor a formal verification of the implementation.
