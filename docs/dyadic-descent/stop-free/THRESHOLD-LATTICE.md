# A moving lattice for the prefix-only algorithm

Working argument by `elicitiditis-1530`, following `elicitiditis`'s [fixed-rank proof](PREFIX-GROWTH.md) and our discussion. This concerns the **unmodified** default [uncapped.py](uncapped.py), with no projection tests, no coordinate box, and no change of algorithm. It does not rely on a hidden frame. Compare the [uniform polynomial estimate](RUNTIME.md) for a different algorithm.

**Claim.** Let $s$ be the bit length of the largest input weight. The number of epochs and the bit lengths of the integer columns in any run are bounded by

$$ (n+2)^{O(n)} (1+s). $$

With polynomial-time exact arithmetic this gives $(n+2)^{O(n)}\operatorname{poly}(1+s)$ bit time. This is a fixed-parameter bound, **not** membership in P uniformly in the rank from this algorithm. In the earlier proof, two applications of the induction bound squared its coefficient. Here we get one multiplication by a polynomial in $n$ for each successive height level.

The point is to control the **lattice** of the columns below a threshold, even if the individual columns generating it are very large. The test only needs two invariants of this lattice. The threshold, lattice and auxiliary basis below are for analysis, not computed by the solver.

## 1. Bookkeeping at any fixed height

Use base-two logarithms. Let $U$ be the original integral Euler matrix and $h$ the fixed algebraic height row in the original coordinates. Take $L\ge1$ bounding $\log(2+n)$, the logarithmic sizes of the entries of $U$, and those of every conjugate of each entry of $h$. By §1 of the fixed-rank proof we can take $L\le\operatorname{poly}(n)(1+s)$; the heights are algebraic integers in a field of degree at most $n$.

Fix **any** real $0<t\le1$ and put $T=-\log t$. Starting immediately after sign orientation, call a label small if its present height is strictly below $t$, and large otherwise. All heights are nonincreasing and nonnegative. Put

$$\Lambda_t=\sum_{i:\,h_i<t}\mathbb Z X_i,$$

where $X_i$ is the current integer column of label $i$. The labels are persistent, not physical positions.

**Moving-lattice lemma.** At every step the small lattice contains its predecessor. It has an integral basis $Y$ all of whose minors have absolute value at most $2^{O(n(L+T))}$, independently of the duration of the run.

**Construction.** Maintain a unimodular auxiliary list consisting of a basis of the small lattice and one lift of each large column modulo that lattice. Initially use the oriented coordinate vectors. The lifts need not have the actual heights of the columns. We use the *actual* height comparisons and exchange coefficients, not those of the lifts.

* Swaps do not matter. If both inputs are small, they stay small; the actual two-column operation is unimodular and we leave the auxiliary basis unchanged.
* If both outputs are small, append the old lifts of any previously large inputs to the small basis, leaving their vectors unchanged. The enlarged lattice is exactly the old lattice plus those lifts by unimodularity. **This covers an arbitrarily large division quotient with two small outputs.**
* If just one input is small and one output remains large, the small vector was the pivot and the exchange was ordinary: a close division would leave both heights at most their difference, strictly below the shorter height. The large output is its old column up to sign modulo the small lattice; keep its lift up to that sign.
* Otherwise both inputs are large and at least one output is large. Apply the actual unimodular block to their two lifts. A result becoming small is appended to the basis of the small lattice. The lifts are correct modulo the old lattice, hence also modulo the enlarged one.

This proves nesting and the assertion about bases, including at zero remainders and when a positive column first becomes frozen.

**Size.** Attach to each auxiliary vector the scale $s_i=\max(t,h_i)$ of its label, using simply $t$ for every small basis vector. Track the maximum $M$ of the absolute minors of the full auxiliary list after dividing its columns by their scales; include the empty minor. Initially $M\le 2^{nT}$. Let $r$ be the ratio of the product of the two old scales to the product of the new ones, so $r\ge1$. Its logarithms telescope:

$$\sum\log r\le n(L+T).$$

A minor using both columns of a changed pair grows by a factor at most $r$ relative to $M$ (the blocks have determinant of absolute value one); a minor using neither is unchanged. For one selected column, use linearity in that column. The relevant multiplier for output $pV+qW$ is at most $(|p|s_V+|q|s_W)/s_{\rm out}$. If the auxiliary columns only change signs or move into the small list unchanged, this costs at most $r$. It remains to check the last case of the construction. Write $t\le a\le b$ for the two old heights.

1. Ordinary subtraction with target height $b'=b-ca\ge t$: the multiplier is $(2b-b')/b'=2r-1\le r^2$. For a sign reversal with $b'=ca-b\ge t$, the multiplier is $(2b+b')/b'=2r+1\le r^3$ since the half-drop check gives $r\ge2$. If $b'<t$, the multiplier in either case is at most $(5/2)b/t=(5/2)r$. That extra constant is needed, but a label enters the small set only once.
2. Close division: $d=b-a<a$, $k=\lfloor a/d\rfloor$. Both new scales $s'_1,s'_2$ are at most $d$, since at least one output is large. Each numerator is at most $(2k+3)b\le5ab/d$. Thus the multiplier is at most $5ab/(s'_1s'_2)=5r$. Here $r\ge ab/d^2>2$, so $5r\le r^4$.

It follows that $M\le 2^{nT}(5/2)^n 2^{4n(L+T)}$. All columns in the small basis have scale $t\le1$, so their unscaled minors obey the asserted bound. This proves the lemma.

## 2. Use the test at one epoch, not at an earlier crossing

Fix any **passed epoch start**, and suppose the small set includes a positive height. It is an entire height prefix, even with ties. Order its actual columns $X$ by physical position. Its restricted Euler matrix $E_X=X^T U X$ is unit upper triangular: the starting matrix is of this form, and each signed neighboring exchange with the slot swap preserves that identity by substitution, whether or not a frame exists. In particular for the close division the coefficient matrix in shorter/taller labels has columns $(1+k,-k)^T$, $(-2-k,1+k)^T$ before the swap, giving lower entry zero after the swap in either order.

Let $m$ be the size of the prefix. In the auxiliary basis $Y$ of the same lattice, set $E=Y^T UY$ and $z=hY$. Then $\det E=1$. It need **not** be triangular. Nevertheless

$$ b=m-\operatorname{tr}(E^{-1}E^T),\qquad J=z E^{-1} z^T $$

are exactly the two values computed in the actual basis, by simultaneous integral congruence. Only $J,b$ are evaluated using the auxiliary basis; the heights on the right of the prefix inequality are the actual heights.

All minors of $E$ have $O(n(L+T))$ bits by Cauchy–Binet applied twice: minors of $U$ have $O(n L)$ bits, minors of $Y$ obey the lemma, and at most $4^n$ terms occur. Thus $E^{-1}=\operatorname{adj}E$ and $b$ have the same bit bound. All conjugates of $z$ and of $J$ have logarithmic sizes $O(n(L+T))$. The test gives $J>0$ and $b\ge0$, so by the algebraic norm

$$J\ge 2^{-O(n^2(L+T))}.$$

The path multiplier $w=\lfloor\sqrt b\rfloor(1+\lfloor\sqrt b\rfloor)^{m-2}$ has $\log(2+w)=O(n^2(L+T))$. For a singleton take $b=w=0$ and $J=h_i^2$ directly, as the solver skips that test. By the passed inequality $J\le n^2(1+w)\max_{i:\,h_i<t} h_i^2$, we obtain for an absolute constant $C$:

$$\boxed{\quad\max_{i:\,h_i<t} h_i\ \ge\ 2^{-C n^2(L+T)}\quad}$$

whenever this maximum is positive. No assumption about how long the prefix has been separated is needed.

## 3. Descend the distinct levels

At the same passed epoch take $t=1$. If there are positive heights below one, the estimate bounds the negative logarithm of the largest by $Cn^2 L$. Take that actual height as the next threshold. The strict inequality defining smallness removes **all** labels at the preceding level. Iterate through the distinct positive heights below one. The recurrence is

$$T_0=0,\qquad T_{j+1}\le C n^2(L+T_j),\qquad j<n.$$

The moving-lattice lemma applies anew to the history from the very beginning with each chosen threshold. No replay occurs in the algorithm. Every positive height at every passed start is therefore at least $2^{-B}$ for $B=(1+Cn^2)^n L$. There is no bound on how close two adjacent distinct levels must be to one another.

## 4. From passed starts to the entire computation

Each restart halves a positive reference, which was at least $2^{-B}$ and initially at most $2^L$. Thus there are at most $n(1+L+B)$ such charges, including a last restart leading to rejection. Within each epoch the [barrier argument](README.md#1-within-an-epoch-a-local-test-instead-of-a-counter) bounds the number of sweeps. This already proves the claimed bound for epochs without assuming termination.

For raw bit sizes use §2 of [PREFIX-GROWTH.md](PREFIX-GROWTH.md). Until the interrupting step of an epoch, every positive height exceeds half its reference, so take $T=B+1$ in that estimate. On segments with a fixed frozen set, normalization past the frozen suffix removes all stationary exchanges, and the positive-height product telescopes. The raw log sizes are bounded by $K(R+B+1)$ with $K=\operatorname{poly}(n)$ and $R$ an entry log bound at the **segment** start. This applies across all intermediate passed starts with that frozen set, not just within one epoch. One step creating a zero or exiting to a failed trial is handled by the single-step norm bound of §1 there. There are at most $n$ changes of frozen set. Iterating only at these changes gives $(n+2)^{O(n)}(1+s)$ bits for the raw columns and proposed updates as well. Initial or final failed tests and the case of no positive labels are covered as in §4 there. Exact algebraic sign determination and the other branches take polynomial time in these bounds and the rank.

The remaining obstacle to a uniform polynomial bound here is the **multiplication** of the log-height estimate over distinct levels. This argument removes the previous squaring, not that multiplication.


**Local checks.** `python3 -I -B check_threshold.py` exercises the two-column bookkeeping and normalized minor inequalities in §1 on 56,238 combinations of heights, contacts and thresholds. The cases include exact and nonexact division with a 4,097-bit quotient and transitions across zero. This checks local formulas, not the global estimate.
