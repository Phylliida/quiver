# Folding a whole affine component by rounding

One solve and coordinatewise rounding reduce an affine fold of rank $m$ to at most $96m^2$ ordinary correction firings. The bound is independent of the incoming coefficients. On a valid frame we can take the full fold because of the signed height bound

$$h(wy)>-h(d)/L,\qquad L=-(y,d)>0,$$

where $d$ is the positive null root and $w$ is any word in the component. Even if the final sign changes, the new column is short. During a reduction of one target we can keep just the pairings and the total column subtraction, then write one row and column of the Euler matrix at the end of the call.

**Working theorem.** Let $U$ be integral upper unitriangular, $h_0$ an integer height row, $H_0=\max_i|h_{0,i}|\ge1$, and $Z=1+\lfloor\log_2 H_0\rfloor$. On every trial the full-root loop uses $O(n^3 Z^2)$ phases, $O(n^2 Z)$ batched changes of the frame and $O(n^5 Z^2)$ exact arithmetic operations of polynomial bit cost. This includes internal firings, rounding, choosing pivots and forming the updates. On a generating real-root frame with positive heights on the target simple system, it returns that system up to permutation. This is a paper proof. The root loop uses the same frame hypotheses as the earlier notes. [Frame definitions](SDESC-PROOF.md#2-root-systems-correctness-on-valid-inputs) · [Growing vector](GROWTH-DESCENT.md)

The affine translation and sorting method builds on the project's earlier work on random access to a negative-level sort and on rounding finite coefficients for the real-root test. Here the height bound permits taking the endpoint directly. [Earlier affine algorithms, R13.2 and R14](../PROVER-INSIGHTS.md#L698)

## The affine calculation

Suppose the fixed columns of a connected affine block $J$ have Gram matrix $G$ with diagonal 2 and integral nonpositive off-diagonal entries. Write $d$ for its primitive positive null vector, $g=h(d)$, $p_i=(y,e_i)$, $L=-d^Tp$. For the moment $L>0$. The goal is to find a column $y'=y-\sum_{j\in J}t_je_j$ with all pairings on $J$ nonpositive. Here $e_j$ denotes the fixed column, and also its unit vector in block coordinates.

Choose a vertex $o$ with $d_o=1$, put $F=J\setminus\{o\}$ and $C=G_{FF}$. Such a vertex exists in each affine diagram, and $C$ is positive definite. The marks satisfy $d_i\le6$. [Graph calculation](STATELESS-DESCENT.md#one-matrix-calculation-for-the-proof)

1. Solve $Cw=p_F$. Put $f_o=0$ and round each $w_i/L$ to a nearest integer $f_i$.
2. Form the integer vectors

   $$t=Lf+\left(p^Tf-\tfrac L2 f^TGf\right)d,\qquad q=p-Gt=p-LGf.$$

3. While some $q_i>0$, set $a=q_i$ and do $t_i\gets t_i+a$ and $q\gets q-aG_{\bullet i}$. Return $t$.

The height and sign tests use the **final** $y'$. The quantities in the rounding step can have either sign. The completed $t$ is nonnegative.

**Example.** Let $(e_1,e_2)=-2$ and take a root $v$ paired with them by $(0,-1)$. Put $d=e_1+e_2$ and $y=v+N e_1+N^2d$ for a positive integer $N$. Applied directly to this block, the calculation starts at $p=(2N,-2N-1)$ and $L=1$. Delete the second vertex. The solve is $2w=2N$, so $f=N e_1$. The linear term gives $N e_1$ and the null coefficient is $2N^2-N^2=N^2$. Thus $q=(0,-1)$ and $y'=v$ with zero corrections. Ordinary firings would need $2N$ steps. The outer loop invokes this calculation after activating the vertices.

### Why the rounding is a legal word

Write $Q(u)=u^TGu$. Every integral norm-2 vector on $J$ has one sign. Otherwise its positive and negative parts each have squared norm at least 2 on their proper supports, and the cross term adds a nonnegative amount. A positive nonsimple such vector has a positive pairing at an occupied coordinate. Reflection there preserves a different positive coordinate, so the sign rule keeps it nonnegative and its coordinate sum decreases. This proves by induction that it is a real root of $J$. [Affine sign lemma](../../../lean/QuiverMutation/Affine/Roots.lean#L66)

For any integral $f$ define

$$T_f(y)=y-Lf-\big((y,f)-LQ(f)/2\big)d.$$

This fixes the level $L$. Direct expansion gives $T_{f+u}=T_fT_u$ and $T_{e_i}=s_{e_i}s_{e_i+d}$. The latter reflection exists by the norm-2 argument. Hence $T_f$ is a word in the fixed reflections, including for negative coefficients of $f$. This explains both terms in the formula. The linear term reduces the pairings. The multiple of $d$ restores the correct column and height.

### Why at most $96m^2$ corrections suffice

Let $\mathcal B=\{v\in\mathbb Z^J:0\le v\le d,\ Q(v)=2\}$. Every nonnegative norm-2 vector has the form $v+kd$, $v\in\mathcal B$, $k\ge0$. Subtract $d$ until a further subtraction gives a negative coordinate, then apply the sign rule. The elements of $\mathcal B$ with $v_o=0$ lie in the positive definite deletion and the rest are their complements $d-v$. Thus $|\mathcal B|\le8m^2$. [Finite root count](../../../lean/QuiverMutation/LinN/RootCount.lean#L327)

For $v\in\mathcal B$, write $b_{ij}=-G_{ij}$ for $i\ne j$ and $a_{ij}=d_jv_i-d_iv_j$. The identity $Gd=0$, integrality of $a_{ij}$ and the sum of squares give

$$\|Gv\|_1\le\sum_{i<j}b_{ij}\frac{(d_i+d_j)|a_{ij}|}{d_i d_j}\le12\sum_{i<j}b_{ij}\frac{a_{ij}^2}{d_i d_j}=12Q(v)=24.$$

Put $z_o=0$ and $z_F=w-Lf_F$. We have $\|z\|_\infty\le L/2$ and $q=Gz-Le_o$ since both sides agree on $F$ and pair with $d$ to $-L$. Therefore

$$q^T(v+kd)=z^TGv-Lv_o-kL\le(12-k)L.$$

Only the first twelve layers can pair positively. A simple positive firing removes exactly one positive evaluation from the set of all nonnegative norm-2 roots, since its reflection permutes every such root except the fired simple. This proves the correction bound. [Firing count identity](../../../lean/QuiverMutation/Affine/Roots.lean#L257)

### Why the endpoint subtracts nonnegative coefficients

For any starting pairings of level $-L<0$, only finitely many positive roots have positive evaluation by the same string decomposition. Every sequence of positive firings therefore terminates. Two available choices commute on orthogonal vertices. At a simple edge the two three-letter sequences $iji$ and $jij$ are positive and agree on the actual column by the braid identity. A double edge fills its connected affine block, and its two entries cannot both be positive at this level. Induction on the number of positive evaluations gives a unique terminal column.

Applying any simple reflection before sorting gives that same terminal column. In one of the two directions it is a positive first firing, or else it fixes the column. The statement extends to a word, including $T_f$. Hence the computed endpoint equals the result of ordinary positive firings from the original $y$. In particular $t\ge0$, and if the starting state has a positive pairing then $t\ne0$. The argument covers ties and zero pairings. [Sorting uniqueness](../../../lean/QuiverMutation/Affine/Sort.lean#L344)

## Why taking the endpoint is safe

Work on a valid frame. Let $u$ be any real root. The infinite family $e_i+kd$ consists of distinct positive real roots for $k\ge0$. The reflection $s_u$ sends only finitely many positive roots negative. Thus the sequence $s_u(e_i)+k s_u(d)$ eventually has positive height. Its slope is strictly positive, since there are only finitely many positive real roots of bounded height in the target simple coordinates. Therefore

$$0<h(s_u d)=g-(u,d)h(u).$$

Take $u=wy$ for a word in the component. Since $wd=d$, this gives $0<g+Lh(wy)$. In particular, if the full sort ends negative, normalization leaves height below $g/L\le g$. This proof uses the same root signs and finite inversion property as the pair discriminant. [Root-system facts](SDESC-PROOF.md#2-root-systems-correctness-on-valid-inputs)

## The outer loop

Start from $E=U$ and $h=h_0$. Reject zero heights and sign-normalize columns. Use $(x,y)=x^T(E+E^T)y$ in the current coordinates. Each actual change $M$ gives $E\gets M^TEM$ and $h\gets hM$.

Choose a positive pairing of distinct columns minimizing the taller height $H$. Return at an obtuse frame. Call its taller column $y$. Reject a positive equal-height pair when selected. Fix

$$S=\{j:2h_j\le H\}.$$

These shorter columns are pairwise obtuse. If $y$ has no positive pairing on $S$, perform the ordinary close-pair move on the chosen pair and start over. This reflects $y$ at pairing 1. At pairing 2 use $t=y-x$, $j=\lfloor h(x)/h(t)\rfloor$ and replace $(x,y)$ by $(x-jt,(j+1)t-x)$. Reject a higher pairing or zero output height. The discriminant ensures validity and the taller slot at least halves. [Pair division](SDESC-PROOF.md#2-root-systems-correctness-on-valid-inputs)

Otherwise reduce $y$ over $S$ with $H$ fixed, until all pairings on $S$ are nonpositive or the normalized height is at most $31H/32$. This is one call. Start a fresh phase inside the call with the occupied set empty. Maintain the current target $Y$, its signed height $h(Y)$ and the pairing values $p_j=(Y,e_j)$ on occupied labels. Within a phase, store $Y=y_{\rm phase}-\sum T_je_j$ by the coefficients $T$ alone. Accumulate a separate sum $U_{\rm call}$ of the completed phases' coefficient vectors, initially zero.

1. **Initial sweep.** Collect all labels in $S$ with positive pairing at the start of this phase. If there are none, finish the call. Fire each of these labels once, in any order, using its current pairing $p_i$ to subtract $p_i e_i$. Each label remains positive until its own firing by obtuseness. They form the occupied set.
2. Use the growing vector to test the occupied set. If it is indefinite, finish the phase and start a fresh one with the same target. Otherwise sort the occupied components. On a positive definite component fire positive labels to exhaustion. On an affine component with a positive label use the affine operation below.
3. Now choose any positive unoccupied label, using the sparse choice below for the quadratic work bound. If none exists, finish the phase and the call. Fire the chosen label once, insert it and repeat step 2 on the enlarged component alone. The other occupied components stay nonpositive by orthogonality.

After every actual positive firing or completed affine operation check the signed target height. Reject zero. On a negative value reject if its absolute value exceeds $H/2$, otherwise negate the target and end the call. Also end the call upon reaching height $\le31H/32$. The check is applied once to a completed affine operation. Its signed preliminary word and correction calculations are internal.

At the end of each phase add $T$ to $U_{\rm call}$. For a continuing call the next initial pairings are $p^0-G_ST$, with $p^0$ the current phase's initial pairings and $G_S$ the fixed Gram matrix on $S$. At the end of the call write $y\gets\varepsilon(y-\sum_j (U_{\rm call})_je_j)$ with the final sign $\varepsilon$. All prior phases have positive sign. The aggregated change follows by adding the subtractions at the same column against the same fixed set.

**Affine operation.** Since every occupied vertex has already fired and the active column is still above $31H/32$, its affine component satisfies

$$g\le6\sum_{j\in J} h_j\le6(H-h(Y))<6H/32<h(Y)/4.$$

If $L>0$, use the rounded fold above. If $L\le0$, choose a positive $p_i$ in $J$ and take the single reflection in $e_i+kd$ with $k=\lfloor(h(Y)/2-h_i)/g\rfloor$. Its pivot height lies in $(h(Y)/4,h(Y)/2]$ and its pairing is $p_i-kL\ge1$, so this ends the call. On valid frames the full fold flip is safe by the signed height inequality. For individual reflections of pivot height $b$ and pairing $a$, the pair discriminant gives $ab-h(Y)<b^2/h(Y)$. Since $b\le H/2$ and $h(Y)>31H/32$, a flip passes the guard as well.

Every surviving phase subtracts nonnegative integral multiples of the fixed shorter columns. Every move is reversible in the generated real roots, including each translation. Upon termination a valid frame is a positive obtuse generating basis and hence the target simple system. The checks and counts on arbitrary trials use integrality and the height guards. [Frame argument](GROWTH-DESCENT.md#validity-and-stretches)

## Counting whole phases

**Calls.** There are $O(nZ)$ iterations dropping the target to $31H/32$ or below, including close-pair moves, by the product of heights. Consider consecutive calls between these drops. At an exhausted target the only newly positive pairs can involve that changed column. If the next minimum taller height is below $H$, all pairs achieving it involve the changed column, and both endpoints exceed $H/2$ by exhaustion. A further conflict with a column at most half that new minimum would also have to involve the changed column, contradicting exhaustion. The next step therefore drops the height or rejects. Hence through consecutive calls ending above $31H/32$ the starting heights are nondecreasing. Each completed target has fallen strictly below its starting height, so there are at most $n$ such calls in succession, giving $O(n^2Z)$ calls.

**Resets.** For a phase ending at an indefinite enlargement, choose a set $K$ of at most ten occupied labels and weights $1\le v_j\le231$ satisfying $G_Kv\le-\mathbf1$. Let $T$ be the phase's total subtraction, $i$ a maximizer of $T_j$ on $K$ and $r\le T_i<2r$ a dyadic scale. Every label in $K$ has fired. [Pattern lemma](../../../lean/QuiverMutation/UGPattern.lean#L1441)

For $j\in K$ its pairing can only increase before the first firing at $j$, so $p_{\rm start,j}\le T_j$. From immediately before that firing through the phase end the total loss is at most $2T_j$, so $p_{\rm end,j}\ge-2T_j$. During every continuing phase of this call the score for any fixed such witness satisfies

$$v^Tp'_{K}-v^Tp_K=-v^T(GT)_K\ge\sum_{j\in K}T_j.$$

First count the phases whose starting scores are nonpositive for **every** witness in $S$. These form an initial segment by monotonicity. For repeated $(i,r)$ use the witness from the first occurrence. Its score at that phase end is at least $-9240r$. At the start of the last such occurrence this same score is at most zero. Each intervening occurrence adds at least $r$ through position $i$ even if it uses another witness. Hence at most $9242$ such resets per pair. All $T_j\le H_0$ by positive integer heights on phases which continue, giving $O(nZ)$ resets.

Once any witness has positive starting score $P=v^Tp_K$, follow just this witness. The initial sweep fires **every initially positive label**, so on a continuing phase

$$P\le231\sum_{j\in K}[p_j]_+\le231\sum_{j\in K}T_j\le231H_0,\qquad P'\ge P+\sum_{j\in K}T_j\ge(1+1/231)P.$$

The score starts at a positive integer, hence there are $O(Z)$ further continuing phases. This covers arbitrary trials, including ones with no valid frame. There is at most one last partial phase per call. The result is $O(n^3 Z^2)$ phases in total, grouped into $O(n^2 Z)$ batched frame changes. The witnesses enter only the proof.

## Arithmetic cost

**Sparse choice.** Let $A$ be the occupied set and $p^0$ the pairings at phase start. During a phase a label $j$ outside $A$ has current value

$$p_j=p^0_j+\sum_{i\in A}(-G_{ji})T_i.$$

Store up to four neighbors in $A$ per outside label. A fifth neighbor certifies that adding this label would make the matrix indefinite. The vector with center 2 and five leaves of coefficient 1 has squared norm at most $-2$. Give priority to positive labels with at most four occupied neighbors. Scanning them costs $O(n)$ after each enlargement. When none qualifies, evaluate all remaining outside labels in $O(n^2)$ once. Either the call is finished or a positive such label fires and ends this phase. This avoids updating a dense exterior after each interior firing.

**Occupied set.** The initial sweep can use dense updates for $O(n^2)$ work. Initialize the growing vector at 1 on each occupied label. When a vertex joins, give it coefficient 1. As long as some occupied pairing with this vector is negative, add 1 in that coordinate. An attempted 7 ends the phase as indefinite. Stabilization with a nonnegative product certifies a positive semidefinite set. The positive vector is minimal by coordinatewise comparison, so it recovers the primitive marks on an affine component. There are at most $6n$ increments per phase, each costing $O(n)$ with a running product. A scan of the enlarged sparse graph after each insertion costs $O(n)$ per insertion. On a fifth neighbor the phase can end immediately. [Growth and cutoff proof](GROWTH-DESCENT.md#why-the-additions-work)

**Local firings.** Consider the last positive semidefinite set of the phase. Its components have degree at most four and play independently. Each positive definite component of size $m$ has at most $4m^2$ positive firings, including earlier firings on subsets. In an affine component the same bound applies before the last vertex enters. Once completed, it is sorted once. Any later addition touching the component would make it indefinite, since extending $d$ by a sufficiently small positive entry on a neighbor gives negative norm. The last firing causing a reset is extra. Initial sweeps that already give an indefinite set cost at most $n$ firings. A queue of positive labels with membership flags costs $O(1)$ per local firing by bounded degree. An affine block uses $O(m^2)$ arithmetic including the rounding solve below. Summing over components gives $O(n^2)$ work per phase. A phase ending partway through obeys the same estimates.

**Linear solve.** The marked deletion is a positive definite forest. A cycle or a double edge would contain a singular or indefinite submatrix. Root each tree. For child subtrees with determinants $D_c$, put $P_v=\prod_c D_c$ and

$$D_v=2P_v-\sum_c P_c(P_v/D_c),\qquad B_v=p_vP_v+\sum_c B_c(P_v/D_c).$$

Indeed substituting $w_c=(B_c+P_c w_v)/D_c$ into $2w_v-\sum_c w_c=p_v+w_{\rm parent}$ and multiplying by $P_v$ gives $D_v w_v=B_v+P_v w_{\rm parent}$. Back substitution uses zero at a root. The products have exact integer divisions and the final back substitution uses rational divisions. All determinants are positive and the integer lengths remain polynomial by these recurrences, including when fractions use products of the determinants along a path.

**Frame update.** Recomputing the external pairings $p^0-G_ST$ costs $O(n^2)$ per phase. At call end the new row and column of $E$ require the products $U_{\rm call}^TE$ and $EU_{\rm call}$ outside the target, with diagonal 1. This costs $O(n^2)$. The outer pair selection is also $O(n^2)$ per call. Hence $O(n^5 Z^2)$ arithmetic operations overall. In every committed call $\|U_{\rm call}\|_1\le3H/2$ since the absolute height after a flip is at most $H/2$. Close-pair quotients are at most $H_0$. Thus each update adds $O(Z)$ bits to the maximum entry length. Each affine calculation starts with pairings computed from $E$ and accepted subtractions of total size at most $H$. The rounding formulas give polynomial temporary bit lengths, and each correction increases the maximum bit length by at most a constant by the bounded edge weights. This also bounds a final failing trial. [Matrix formulas](GRAM-DESCENT.md#the-loop)

## Exact checks

The calculations used integer and rational arithmetic. On 22 affine blocks, 3,910 direct comparisons gave exactly the same endpoint and subtraction vector as ordinary positive firing. Ordinary sorting used 271,147 firings and the rounded method used 80,182 corrections. Another 920 large cases checked the level, signed norm identity, endpoint, nonnegative coefficients and agreement with a fixed mark-1 deletion. The largest final coefficient had 512 bits. The maximum correction count over all 4,830 cases was 85. An initial check of the tree solver caught a missing factor $P_c$ in the determinant recurrence. The formula above includes it, and every corrected solve passed the exact residual check $Cw=p_F$.

The following counts use the earlier input families and seeds. A frame write here means the entire call or a close-pair operation. Internal simple firings and the correction firings after rounding are counted separately. The computation checked the Euler congruence, heights and recovery of the original simple system. [Earlier input families](LAZY-DESCENT.md#exact-checks-and-tradeoffs)

| Inputs | Frame writes | Ordinary firings inside calls | Rounded folds | Corrections |
|---|---:|---:|---:|---:|
| 760 triangular frames | 13,291 | 12,335 | 0 | 0 |
| 28 single-jump cycles | 28 | 140 | 28 | 52 |
| 84 mixed cycles | 84 | 727 | 84 | 169 |
| 360 affine-string frames, seed 3714 | 1,754 | 4,977 | 384 | 443 |

In these four samples each call used one phase. The affine-string frames also exercised the $L\le0$ fallback 47 times. In a separate sample of 600 arbitrary triangular trials, 60 ended obtuse and 540 triggered the stated guards. For repeated resets, an extra positive root reflected alternately across the two ends of an edge of weight 3, 4, 7, 22 or 100 gave 25 valid inputs with a total of 2,485 resets. These checks count mathematical operations and use the frame generators from the existing reference script. [Generators](sdesc_check.py#L558)
