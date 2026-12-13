# A linear height-bit bound for rounded phase descent

**Working theorem.** Write $Z=1+\lfloor\log_2 H_0\rfloor$ for the bit length of the largest absolute initial integer height, with $H_0\ge1$. On a generating real-root frame of rank $n$ with positive heights on the target simple system, rounded phase descent uses at most $2^{25}n^3Z$ phases. Thus the full-root loop takes **$O(n^5Z)$ exact arithmetic operations**. The same bound holds on every trial if the loop rejects a request to begin a phase beyond this limit. Count nonempty phases, including the last phase of a call. An empty sweep just finishes the call. A close-pair operation is counted separately in the outer loop. The original argument gives $O(n^5Z^2)$ operations on arbitrary trials without a phase limit. [Rounded phase descent](PHASE-DESCENT.md#the-outer-loop)

This is a paper proof. It adapts the reference-time grouping, propagation and geometric counting of Theorem N. The rounded affine operation may cross a sign wall in the middle of its word. The lemma below controls the resulting change directly at the two endpoints. Multiplying the deficit by the current target height then supplies a common unit for all payments. [Theorem N blueprint](../../lean-ug/LINN-BLUEPRINT.md) · [Abstract reset count](../../../lean/QuiverMutation/LinN/TotalEG.lean)

## Setup

Use the phase rule with its existing $31/32$ stopping fraction. A call starts at a minimum taller height $H$ of a positive pair, targets slot $\ell$ and uses the fixed labels $S=\{i:2h_i\le H\}$. The columns of height strictly below $H$ are pairwise obtuse. The call writes only $\ell$. The other possible outer operation treats a close pair, by one reflection at pairing 1 or by division at pairing 2. All heights are positive integers and nonincreasing. We analyze finite prefixes on valid frames.

Within each call, expand the calculation for bookkeeping. Each completed affine sort with $L>0$ contributes the nonnegative total subtraction of a positive play on its component. The signed preliminary translation and its corrections are accounted for by their sum. Each phase returning to the start of the phase loop after an indefinite enlargement is called a **reset**. At every reset the target is still positive, of height above $31H/32$. For the phase subtraction $T$ and pairings $p_j=(y,e_j)$ of the current target $y$ with the fixed columns, we have

$$p'=p-G_ST,\qquad T\ge0,\qquad p_j\le T_j\quad(j\in S).$$

The last inequality follows from the initial sweep. Every initially positive label fires at least its starting value before it can lose anything. Each occupied label has fired, hence $p'_j\ge-2T_j$ there, counting losses from immediately before the first firing. At each reset the pattern lemma gives a connected set $K$ of at most ten occupied labels and integral weights $1\le v_j\le231$ with $G_Kv\le-\mathbf1$. One can take a connected component of a witness. Choose a **charge label** $j\in K$ maximizing $T_j$ on $K$, so $T_j\ge1$. [Pattern lemma](../../../lean/QuiverMutation/UGPattern.lean#L1441) · [Connected witness](../../../lean/QuiverMutation/Lin28/Strategy.lean#L896)

## A signed affine endpoint has large pairing

Suppose a completed $L>0$ fold on a connected affine component $J$ changes a positive root $y$ to a negative root $-z$. Here $y$ denotes the column immediately before this fold. Let $G=G_J$, let $d$ be the positive primitive null vector and put $t=y+z$ in $J$ coordinates. Then $t\ge0$, $q_i=(-z,e_i)\le0$, $-d^Tq=L\ge1$, and

$$Q=t^TGt=4+2(y,z),\qquad -q^Tt=Q/2.$$

We claim **$(y,z)\ge2$**. Suppose $Q\le6$. Pick $j$ with $q_j<0$. Integrality gives $t_j\le3$. For $r_i=t_i/d_i$, $w_{ab}=-G_{ab}$ on edges, the sum of squares reads

$$Q=\sum_{a<b}w_{ab}d_a d_b(r_a-r_b)^2.$$

Each edge contribution dominates $|r_a-r_b|$ because $d_b t_a-d_a t_b$ is integral. Following a path from $j$ gives $r_i\le9$, hence $t_i\le27$ for $d_i\le3$.

Higher marks occur only in the affine tripods with arms $(2,4,4)$ or $(2,3,6)$, counting the extra step to zero at each tip. Let the center mark be $M\in\{4,6\}$. Along an arm with decrement $s\ge1$ the sum of $1/(d_a d_b)$ from the center to mark $b$ is $(1/b-1/M)/s$, by telescoping. Thus on the path from $j$ to $i$ the sum is at most $1+1/d_i-2/M$. Cauchy–Schwarz gives

$$t_i\le d_i\left(3+\sqrt{6(1+1/d_i-2/M)}\right).$$

For $d_i=4,5$ this is below 28. For $d_i=6$ it is $6(3+\sqrt5)<32$. Hence every $t_i\le31$. [Affine marks](STATELESS-DESCENT.md#one-matrix-calculation-for-the-proof)

Every label in $J$ already fired at least once in this call before the affine operation. Consequently

$$h(y)+h(z)=h(t)\le31\sum_{i\in J} h_i\le31(H-h(y))<h(y),$$

where the last inequality uses $32h(y)>31H$. This contradicts $h(z)>0$. The endpoint pairing bound follows. The signed height inequality of phase descent gives $h(z)<h(d)/L<h(y)/4$. [Safety of a full fold](PHASE-DESCENT.md#why-taking-the-endpoint-is-safe)

A single reflection which flips the sign gives $z=a\beta-y$ with $a=(y,\beta)\ge2$, hence $(y,z)=a^2-2\ge2$ as well. Here $h(\beta)\le H/2$ and $h(y)>31H/32$. The pair discriminant gives $h(z)<h(\beta)^2/h(y)<h(y)/2$. This includes the $L\le0$ fallback.

## A deficit measured in height units

For any fixed witness set $K$ put $b=\sum_{i\in K}v_i e_i$, $P(y)=(y,b)$ and

$$\boxed{V(y)=h(y)\big(4620-P(y)\big).}$$

Use two facts about real roots. For every real root $u$, $(u,b)h(u)<h(b)$. Thus $P(y)<2310$ whenever $y$ is at least as tall as $K$. Also, for distinct positive real roots $y,z$ with $h(y)>h(z)$ and $a=(y,z)\ge2$,

$$P(y)\le\mu P(z),\qquad \mu=(a+\sqrt{a^2-4})/2\ge1.$$

These are the project's positivity and imaginary-direction lemmas. For the first, restrict $h\circ s_u$ to the obtuse root subsystem on $K$. It has finitely many inversions by the ambient sign and inversion properties. Reflect successively at negative simple evaluations. Each such step removes one inversion and weakly lowers the evaluation on $v$ because $G_Kv\le0$. The final evaluation is positive. For the second, take $c_0=0,c_1=1,c_{k+1}=a c_k-c_{k-1}$. The roots $c_k y-c_{k+1}z$ eventually have positive heights tending to infinity, since $c_{k+1}/c_k\to\mu$ and the discriminant gives $h(y)/h(z)>\mu$. Apply the first fact to them, divide by $c_k$ and take the limit. [Positivity](../../../lean/QuiverMutation/Lin28/LocalPE.lean#L291) · [Imaginary direction](../../../lean/QuiverMutation/Lin28/LocalWired.lean#L89)

Follow slot $\ell$ from a reset until the first outer write which changes a member of $K$ or leaves $h_\ell<2\max_{i\in K} h_i$. Stop before that write, allowing the completed resets inside its call. Throughout the interval each later call on $\ell$ has $K\subseteq S$. A change to a different slot leaving $K$ fixed has no effect on $V$. For a call on $\ell$, each unflipped phase has

$$P(y')-P(y)=-v^T(G_ST)_K\ge\sum_{i\in K}T_i,\qquad V(y)-V(y')\ge h(y')\sum_{i\in K}T_i.$$

This follows by expanding the difference and using $P(y)<2310$. The inequality applies also to the positive part of a phase before a final sign change. At a sign change the endpoint pairing lemma gives $P(y)\le\mu P(z)$. If $P(y)\le0$ then $P(z)\ge P(y)$, and otherwise $P(z)>0$ and $h(z)<h(y)/2$. Either way $V(z)\le V(y)$.

In a close pair $x,y$ with $x$ shorter, $x$ pairs nonpositively with $K$ by minimality of the taller height and persistence of $K$. The pairing-1 subtraction therefore preserves the inequality. At pairing 2, put $t=y-x$ and $j=\lfloor h(x)/h(t)\rfloor$. The imaginary-direction inequality gives $P(t)\le0$. The short output $x-jt$ has score at least $P(x)$. The tall slot's output $z=(j+1)t-x$ has $P(z)\ge(j+1)P(y)$ and $h(z)\le h(y)/(j+1)$. Thus either tracked slot has nonincreasing $V$. [Earlier discounted budget](../../../lean/QuiverMutation/LinN/Budget.lean#L88)

At a reset $R$ charged to $j$ put $u_R=h(y_{\rm end})T_j$. Since every $p'_i\ge-2T_i$ on $K$,

$$0<V(y_{\rm end})\le9240u_R.$$

So while this witness survives, later resets on $\ell$ charged to the same $j$ consume at most $9240u_R$ **in total**. The later witnesses may be different. This estimate is the source of the single logarithm.

## Grouping resets which share a time horizon

Take time to index outer writes. For each tracked slot $\ell$ list the calls on it containing at least one reset. A reset's failure is the first write specified above, or a fictitious failure after the run. Its reference time $t$ is the start of the last listed call up to and including the failing write. Group resets by $(\ell,t)$. All witnesses in a group survive through the last reset in the reference call, as the shorter columns are fixed inside that call. Let $s$ be the start of the first call containing a group member, and let $D=\log_2(h_\ell(s)/h_\ell(t))$. Write $A=\sum_i\log_2 h_i$.

The number of outer writes is at most $45n^2Z$. At most $22nZ$ drops to $31H/32$ or below occur since $(32/31)^{22}>2$. There are at most $n$ other writes in succession by the minimum taller-height rule. Thus the number $g$ of groups is at most $45n^2Z$. [Outer call count](PHASE-DESCENT.md#counting-whole-phases)

In each group assign each reset an **anchor** in its witness which causes failure, using any member for a fictitious failure. For fixed $\ell$ at most $n$ intervals $[s,t]$ cover a given time. Indeed, take the anchor of the first reset of each such group. Two groups with a common anchor and earlier reference $t_1<t_2$ would both contain its unchanged label until the earlier failure. That failure occurs before $t_2$ and would invalidate both. This is impossible, so the anchors are distinct. In particular $\sum D\le n^2 Z$ over all groups. [Reference-time overlap](../../../lean/QuiverMutation/LinN/GroupsN.lean#L488)

For a group except the last on each slot, let $u$ be the next listed call's start after $t$ and put $\lambda=A(t)-A(u)$. Its anchor $a$ satisfies

$$h_\ell(t)/h_a(t)\le 2^{1+2\lambda}.$$

If failure comes from $\ell$ falling below twice $h_a$, use the loss of $\ell$ up to $u$. For an actual change of $a$, all slots below $h_\ell(t)$ at $t$ were pairwise obtuse. Trace the first change of $a$ back to its positive partner. That partner either started at or above $h_\ell(t)$, or it changed strictly earlier. Continue until reaching the higher set. Each link uses a partner at most as tall as the changed slot, except at a division where it can be twice as tall. The distinct linked slots lose a combined factor at most $2^\lambda$, and the distinct divisions along the chain each cost at least a factor four in the height product. This proves the displayed bound. A batched call has a positive shorter partner at its start, exactly as needed here. [Causal chain](../../../lean/QuiverMutation/LinN/CausalN.lean#L211)

Put $M=2^{D+1+2\lambda}$, and $M=H_0$ for the last group on each slot. Every reset anchor satisfies $h_\ell(s)/h_a\le M$ through the reference resets. For fixed $\ell$ the intervals $[t,u)$ are disjoint, so $\sum\lambda\le n^2 Z$ across all slots. We obtain $\sum\log_2 M\le49n^2 Z$.

## A short propagation argument

Break each group's chronological list between calls at each write dropping $h_\ell$ by at least a factor $32/31$, putting all resets in the dropping call before the break. There are at most $67n^2 Z$ segments by the group bound, the $n$-fold overlap and at most $22nZ$ such slot drops. Between the resets of any one segment all changes to $\ell$ are nonnegative subtractions. This includes changes in intervening calls belonging to other groups. A flip or a division affecting the slot would have caused a break.

Number the segment's resets $1,\ldots,m$. For depth $d=0,\ldots,9$ say that label $i\in K_a$ qualifies at reset $a\le m-d$ if its total coefficient subtracted from slot $\ell$ between the start of $a$ and the end of $m-d$, inclusive, is at most $5^d M$. Count all intervening subtractions. Every anchor qualifies at depth 0 by its height and the total available height. Mark just the first qualifying reset for each label and depth. This marks at most $10n$ resets.

Suppose $i$ qualifies at $a$ at depth $d<9$, and at a later reset $b\le m-d-1$ an edge of $K_b$ joins $i$ to $j$. Put $C=5^d M$. At the end of $a$ the pairing at $i$ is at least $-2C$. At the start of $m-d$ it is at most $C$ by the initial sweep there. Between those endpoints its losses are at most $2C$ from subtractions at $i$, and subtractions at $j$ from $b$ onward add at least their coefficient to the pairing. All other contributions are nonnegative. Hence the total coefficient at $j$ from $b$ through $m-d-1$ is at most $5C$. This proves qualification at $b$ at depth $d+1$.

At an unmarked reset outside the last nine, start at its anchor. Each qualifying label already qualified at an earlier reset, so the preceding implication propagates qualification along every path in its connected witness. Every member lies within nine edges. Consequently $T_j\le5^9 M$ except at most $10n+9\le20n$ resets per segment. This is the aggregate-coefficient version of the fairness argument. [Certificate propagation](../../../lean/QuiverMutation/LinN/Certificate.lean#L424)

## Total

For each remaining reset in the group,

$$\frac{31}{32}h_\ell(t)<u_R\le5^9 M h_\ell(s).$$

This gives at most $24+\log_2 M+D$ dyadic scales. For each charge label and scale the first reset pays for at most $18480$ further resets, since all amounts on that scale exceed half its amount. The global count of these resets is at most

$$18481 n\left(24g+\sum\log_2 M+\sum D\right)\le18481\cdot1130\, n^3 Z.$$

Adding $20n\cdot67n^2 Z$ exceptional resets and at most $45n^2Z$ last phases gives fewer than $2^{25}n^3 Z$ phases. A counter with this limit supplies the same worst-case bound for arbitrary inputs while preserving every valid trajectory. Each phase takes $O(n^2)$ arithmetic operations, including selection and the rounded solve. The outer frame changes still number $O(n^2Z)$. [Phase cost](PHASE-DESCENT.md#arithmetic-cost)

## The linear dependence is sharp for the phase rule

Take simple roots $e_1,e_2,v$ with $(e_1,e_2)=-3$ and pairings of $v$ equal to $(0,-1)$. Starting at $v$, reflect alternately at $e_2,e_1,e_2,\ldots$ for $m\ge1$ steps to obtain $y_m$. The coefficients added are

$$c_0=0,\qquad c_1=1,\qquad c_{k+1}=3c_k-c_{k-1}.$$

Indeed the pairing at the just-used root is $c_k$ and the other is $-c_{k+1}$. Put $B=\sum_{k=1}^m c_k$, and give $e_1,e_2,v$ heights $1,1,32B$. In the frame $(e_1,e_2,y_m)$ take the upper unitriangular form with the specified off-diagonal pairings. This is a valid trial: the frame is a unimodular basis and the reflections recover $v$ from $y_m$. The starting height is $H=33B$. The only positive pairing forces the reverse word. Even at the end $32B>31H/32$, so all $m$ firings occur in one call. Whenever both shorter labels enter, their Gram matrix is indefinite and the phase resets. Thus there are exactly $\lceil m/2\rceil$ nonempty phases. Since $2^{k-1}\le c_k\le3^{k-1}$, we have $Z=\Theta(m)$. This is a lower bound for this phase schedule, not for all algorithms.

## Optional shortcut for alternating resets

At a phase start let $i,j$ in $S$ have pairing $-b$, $b\ge3$. Assume that no label outside the pair in $S$ is positive and that $i$ is the first positive label to fire. If both are positive, fix their sweep order as $i,j$. Write $p=(p_i,p_j)^T$ and $G_2$ for their Gram matrix. After $k$ full alternating pairs of firings, the proposed pairings and total subtraction are

$$q=D^k p,\qquad D=\begin{pmatrix}b^2-1&b\\-b&-1\end{pmatrix},\qquad T=G_2^{-1}(p-q).$$

The entries of $T$ are integral by the two firing formulas. Given current height $h$ and the original call threshold $31H/32$, take the largest $k\ge0$ passing these tests:

- $q_i>0$.
- $32(h-h_i T_i-h_j T_j)>31H$.
- $p_a-G_{ai}T_i-G_{aj}T_j\le0$ for every $a\in S\setminus\{i,j\}$.

To see why one endpoint test suffices, the successive firing amounts are $a_1=p_i$, $a_2=p_j+bp_i$, $a_{r+1}=ba_r-a_{r-1}$. After the first nonpositive amount all later amounts are negative, since the preceding amount was positive. Thus $q_i=a_{2k+1}>0$ certifies positivity throughout. On such prefixes height decreases and exterior pairings only increase. So the passing lengths form an initial interval and each skipped pair is exactly one ordinary reset. Debit $k$ phases against the counter. Resume normally at the first failed extension, without skipping the final exhaustion, height stop or change of schedule.

Build $D,D^2,D^4,\ldots$ up to the first failed test and try the smaller powers in descending order. This costs $O(n\log(k+2))$ operations, or $O(\log(k+2))$ when $S$ is the pair. The counter can bound the largest trial exponent on arbitrary inputs. Trying one candidate pair per phase suffices to preserve the global bound since $\log(k+2)=O(k+1)$. On the family above this skips $\lfloor(m-1)/2\rfloor$ phases, leaving one or two firings. The work at fixed rank on that family drops to $O(\log(Z+1))$ arithmetic operations. This does not claim a logarithmic bit cost.

## Exact checks

- Across 24 affine diagrams, 720 conjugated frames exercised signed folds with endpoint pairing at least 65,023. The largest pairing occupied 1,031 bits. The test constructs a known negative sorted endpoint and checks the signed endpoint identities after activating the block.
- The height-weighted tail inequality passed 5,610 resets in 30 two-pivot examples. Another 96 valid examples used 432 calls with 15,336 resets and carried a common witness across calls. All recovered the starting simple systems. Separate checks covered 126,198 close-pair score and height comparisons.
- The rank-three family was checked at 106 lengths through $m=4096$. At that length $Z=5692$, with 2,048 phases. The shortcut skipped 2,047 of them using 23 endpoint tests, leaving two firings. It agreed with direct replay on 10,000 additional pair calculations, including 1,551 stops for exterior activation and 863 for height. These are exact operation counts, not wall-clock benchmarks or verification of the global proof.
